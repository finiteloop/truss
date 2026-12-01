// Copyright Bret Taylor

use std::io::{self, Read, Write};
use std::sync::Arc;

use rustls::{
    AlertDescription, CertificateError, Connection, Error, PeerIncompatible, ServerConfig,
    ServerConnection,
};

use crate::configuration::{self, Alpn};

pub(crate) const SPAN_LIMIT: usize = 16 * 1024;
const WRITE_BUFFER_LIMIT: usize = 64 * 1024;
const OFFER_LIMIT: usize = 4096;

pub(crate) struct Session {
    connection: Connection,
    alpn: Alpn,
    server: Option<Arc<ServerConfig>>,
    pending_plaintext: usize,
    peer_closed: bool,
    transport_ended: bool,
    close_queued: bool,
    failure: Option<Status>,
    drain_fatal_alert: bool,
    ciphertext: [u8; SPAN_LIMIT],
    ciphertext_first: usize,
    ciphertext_end: usize,
    previewed: usize,
    incoming: [u8; SPAN_LIMIT],
    incoming_first: usize,
    incoming_end: usize,
    offer: [u8; OFFER_LIMIT],
    offered: usize,
}

#[derive(Clone, Copy)]
#[repr(u32)]
pub(crate) enum Status {
    Ok = 0,
    WouldBlock = 1,
    InvalidArgument = 2,
    ProtocolFailed = 3,
    IdentityRejected = 4,
    TrustRejected = 5,
    VersionRejected = 6,
    AlpnRejected = 7,
    CloseNotify = 8,
    Truncated = 9,
    HandshakePending = 10,
}

pub(crate) struct Report {
    status: Status,
    value: u32,
}

impl Report {
    pub(crate) fn status(status: Status) -> Self {
        Self { status, value: 0 }
    }

    fn ok(value: usize) -> Self {
        let value = u32::try_from(value).expect("engine results are bounded by checked spans");
        Self {
            status: Status::Ok,
            value,
        }
    }

    pub(crate) fn packed(self) -> u64 {
        (u64::from(self.value) << 32) | self.status as u64
    }
}

impl Session {
    pub(crate) fn open(bytes: &[u8]) -> Option<Self> {
        let (connection, alpn, server) = configuration::open(bytes)?;
        Some(Self::new(connection, alpn, server))
    }

    fn new(mut connection: Connection, alpn: Alpn, server: Option<Arc<ServerConfig>>) -> Self {
        connection.set_buffer_limit(Some(WRITE_BUFFER_LIMIT));
        Self {
            connection,
            alpn,
            server,
            pending_plaintext: 0,
            peer_closed: false,
            transport_ended: false,
            close_queued: false,
            failure: None,
            drain_fatal_alert: false,
            ciphertext: [0; SPAN_LIMIT],
            ciphertext_first: 0,
            ciphertext_end: 0,
            previewed: 0,
            incoming: [0; SPAN_LIMIT],
            incoming_first: 0,
            incoming_end: 0,
            offer: [0; OFFER_LIMIT],
            offered: 0,
        }
    }

    pub(crate) fn start_server(&self) -> Option<Self> {
        let config = Arc::clone(self.server.as_ref()?);
        let connection = Connection::Server(ServerConnection::new(Arc::clone(&config)).ok()?);
        Some(Self::new(connection, self.alpn, Some(config)))
    }

    pub(crate) fn call(&mut self, operation: u32, bytes: &mut [u8]) -> Report {
        if let Some(failure) = self.failure {
            // Keep the failure terminal for incoming records and application
            // data. Only the transport may drain a queued Rustls alert.
            if !self.fatal_alert_pending() {
                return Report::status(failure);
            }
            return match (operation, bytes.is_empty()) {
                (2, false) => self.emit(bytes),
                (5, true) => Report::ok(2), // Write interest only.
                (8, false) => self.preview(bytes),
                (9, false) => self.acknowledge(bytes.len()),
                _ => Report::status(failure),
            };
        }
        match operation {
            1 if !bytes.is_empty() => self.feed(bytes),
            2 if !bytes.is_empty() => self.emit(bytes),
            3 if !bytes.is_empty() => self.write(bytes),
            4 if !bytes.is_empty() => self.read(bytes),
            5 if bytes.is_empty() => self.state(),
            6 if bytes.is_empty() => self.end_transport(),
            7 if bytes.is_empty() => self.close_notify(),
            8 if !bytes.is_empty() => self.preview(bytes),
            9 if !bytes.is_empty() => self.acknowledge(bytes.len()),
            10 if !bytes.is_empty() && bytes.len() <= OFFER_LIMIT => self.remember(bytes),
            11 if !bytes.is_empty() && bytes.len() <= OFFER_LIMIT => self.check_offer(bytes),
            12 if bytes.is_empty() => self.clear_offer(),
            14 if bytes.is_empty() => self.negotiated_protocol(),
            _ => Report::status(Status::InvalidArgument),
        }
    }

    fn negotiated_protocol(&self) -> Report {
        if self.connection.is_handshaking() {
            return Report::status(Status::HandshakePending);
        }
        let selected = self.connection.alpn_protocol();
        if !self.alpn.accepts(selected) {
            return Report::status(Status::AlpnRejected);
        }
        match selected {
            None => Report::ok(0),
            Some(b"http/1.1") => Report::ok(1),
            Some(b"h2") => Report::ok(2),
            Some(b"postgresql") => Report::ok(3),
            _ => Report::status(Status::AlpnRejected),
        }
    }

    fn fail(&mut self, status: Status) -> Report {
        self.failure = Some(status);
        Report::status(status)
    }

    fn ciphertext_pending(&self) -> bool {
        self.ciphertext_first < self.ciphertext_end || self.connection.wants_write()
    }

    fn fatal_alert_pending(&self) -> bool {
        self.drain_fatal_alert && self.ciphertext_pending()
    }

    fn feed(&mut self, bytes: &[u8]) -> Report {
        if self.peer_closed {
            return Report::status(Status::CloseNotify);
        }
        if self.transport_ended {
            return Report::status(Status::Truncated);
        }
        if self.pending_plaintext != 0 || self.incoming_first != self.incoming_end {
            return Report::status(Status::WouldBlock);
        }
        self.incoming[..bytes.len()].copy_from_slice(bytes);
        self.incoming_first = 0;
        self.incoming_end = bytes.len();
        if let Err(status) = self.process_incoming() {
            self.failure = Some(status);
            if !self.fatal_alert_pending() {
                return Report::status(status);
            }
        }
        Report::ok(bytes.len())
    }

    fn process_incoming(&mut self) -> Result<(), Status> {
        while self.incoming_first < self.incoming_end
            && self.pending_plaintext == 0
            && !self.peer_closed
        {
            let mut bytes = &self.incoming[self.incoming_first..self.incoming_end];
            let count = self
                .connection
                .read_tls(&mut bytes)
                .map_err(|_| Status::ProtocolFailed)?;
            if count == 0 {
                return Err(Status::ProtocolFailed);
            }
            self.incoming_first += count;
            let state = self.connection.process_new_packets().map_err(|error| {
                // A protocol error can queue a fatal alert. Local policy
                // failures below cannot release queued success records.
                self.drain_fatal_alert = self.connection.wants_write();
                protocol_failure(error)
            })?;
            self.pending_plaintext = state.plaintext_bytes_to_read();
            self.peer_closed = state.peer_has_closed();
            if !self.connection.is_handshaking()
                && !self.alpn.accepts(self.connection.alpn_protocol())
            {
                return Err(Status::AlpnRejected);
            }
        }
        Ok(())
    }

    fn preview(&mut self, bytes: &mut [u8]) -> Report {
        if self.ciphertext_first == self.ciphertext_end {
            let mut available = &mut self.ciphertext[..];
            let count = match self.connection.write_tls(&mut available) {
                Ok(0) => return Report::status(Status::WouldBlock),
                Ok(count) => count,
                Err(_) => return self.fail(Status::ProtocolFailed),
            };
            self.ciphertext_first = 0;
            self.ciphertext_end = count;
        }
        let count = bytes.len().min(self.ciphertext_end - self.ciphertext_first);
        bytes[..count].copy_from_slice(
            &self.ciphertext[self.ciphertext_first..self.ciphertext_first + count],
        );
        self.previewed = count;
        Report::ok(count)
    }

    fn acknowledge(&mut self, count: usize) -> Report {
        if count > self.previewed {
            return Report::status(Status::InvalidArgument);
        }
        self.ciphertext_first += count;
        self.previewed = 0;
        Report::ok(0)
    }

    fn emit(&mut self, bytes: &mut [u8]) -> Report {
        let report = self.preview(bytes);
        if matches!(report.status, Status::Ok) {
            self.acknowledge(report.value as usize);
        }
        report
    }

    fn remember(&mut self, bytes: &[u8]) -> Report {
        if self.offered != 0 {
            return Report::status(Status::InvalidArgument);
        }
        self.offer[..bytes.len()].copy_from_slice(bytes);
        self.offered = bytes.len();
        Report::ok(0)
    }

    fn check_offer(&self, bytes: &[u8]) -> Report {
        if bytes == &self.offer[..self.offered] {
            Report::ok(0)
        } else {
            Report::status(Status::InvalidArgument)
        }
    }

    fn clear_offer(&mut self) -> Report {
        self.offer[..self.offered].fill(0);
        self.offered = 0;
        Report::ok(0)
    }

    fn write(&mut self, bytes: &[u8]) -> Report {
        if self.connection.is_handshaking() {
            return Report::status(Status::HandshakePending);
        }
        if self.peer_closed || self.close_queued {
            return Report::status(Status::CloseNotify);
        }
        if self.transport_ended {
            return Report::status(Status::Truncated);
        }
        match self.connection.writer().write(bytes) {
            Ok(0) => Report::status(Status::WouldBlock),
            Ok(count) => Report::ok(count),
            Err(_) => self.fail(Status::ProtocolFailed),
        }
    }

    fn read(&mut self, bytes: &mut [u8]) -> Report {
        if let Err(status) = self.process_incoming() {
            return self.fail(status);
        }
        if self.connection.is_handshaking() {
            return Report::status(Status::HandshakePending);
        }
        if self.pending_plaintext == 0 && self.transport_ended && !self.peer_closed {
            return Report::status(Status::Truncated);
        }
        match self.connection.reader().read(bytes) {
            Ok(0) if self.peer_closed => Report::status(Status::CloseNotify),
            Ok(0) => self.fail(Status::ProtocolFailed),
            Ok(count) => {
                self.pending_plaintext -= count;
                Report::ok(count)
            }
            Err(error) => match error.kind() {
                io::ErrorKind::WouldBlock => Report::status(Status::WouldBlock),
                io::ErrorKind::UnexpectedEof => Report::status(Status::Truncated),
                _ => self.fail(Status::ProtocolFailed),
            },
        }
    }

    fn state(&mut self) -> Report {
        if let Err(status) = self.process_incoming() {
            self.failure = Some(status);
            return if self.fatal_alert_pending() {
                Report::ok(2)
            } else {
                Report::status(status)
            };
        }
        let read = self.connection.wants_read() && !self.transport_ended;
        let write = self.ciphertext_pending();
        let admitted = !self.connection.is_handshaking();
        Report::ok(
            usize::from(read)
                | (usize::from(write) << 1)
                | (usize::from(admitted) << 2)
                | (usize::from(self.pending_plaintext > 0) << 3)
                | (usize::from(self.peer_closed) << 4)
                | (usize::from(self.transport_ended) << 5),
        )
    }

    fn end_transport(&mut self) -> Report {
        if self.transport_ended || self.peer_closed {
            return Report::ok(0);
        }
        self.transport_ended = true;
        if self.connection.is_handshaking() {
            return self.fail(Status::Truncated);
        }
        Report::ok(0)
    }

    fn close_notify(&mut self) -> Report {
        if self.connection.is_handshaking() {
            return Report::status(Status::HandshakePending);
        }
        if self.transport_ended {
            return Report::status(Status::Truncated);
        }
        self.close_queued = true;
        self.connection.send_close_notify();
        Report::ok(0)
    }
}

fn protocol_failure(error: Error) -> Status {
    match error {
        Error::InvalidCertificate(
            CertificateError::NotValidForName | CertificateError::NotValidForNameContext { .. },
        ) => Status::IdentityRejected,
        Error::InvalidCertificate(_) => Status::TrustRejected,
        Error::NoApplicationProtocol
        | Error::AlertReceived(AlertDescription::NoApplicationProtocol) => Status::AlpnRejected,
        Error::PeerIncompatible(
            PeerIncompatible::ServerDoesNotSupportTls12Or13
            | PeerIncompatible::ServerTlsVersionIsDisabledByOurConfig
            | PeerIncompatible::SupportedVersionsExtensionRequired
            | PeerIncompatible::Tls12NotOffered
            | PeerIncompatible::Tls12NotOfferedOrEnabled,
        )
        | Error::AlertReceived(AlertDescription::ProtocolVersion) => Status::VersionRejected,
        _ => Status::ProtocolFailed,
    }
}
