// Copyright Bret Taylor

use std::sync::Arc;

use rustls::client::WantsClientCert;
use rustls::crypto::CryptoProvider;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, ServerName, pem::PemObject};
use rustls::{
    ClientConfig, ClientConnection, Connection, RootCertStore, ServerConfig, ServerConnection,
};

const HEADER_LENGTH: usize = 12;
pub(crate) const CONFIGURATION_LIMIT: usize = 256 * 1024;

#[derive(Clone, Copy)]
pub(crate) struct Alpn {
    protocols: &'static [&'static [u8]],
    allow_absent: bool,
}

impl Alpn {
    fn parse(value: u8) -> Option<Self> {
        let protocols: &[&[u8]] = match value {
            0 => &[],
            1 | 4 => &[b"http/1.1"],
            2 => &[b"h2"],
            3 => &[b"postgresql"],
            5 => &[b"h2", b"http/1.1"],
            _ => return None,
        };
        Some(Self {
            protocols,
            allow_absent: value == 4 || value == 5,
        })
    }

    fn protocols(&self) -> Vec<Vec<u8>> {
        self.protocols
            .iter()
            .map(|protocol| protocol.to_vec())
            .collect()
    }

    pub(crate) fn accepts(&self, selected: Option<&[u8]>) -> bool {
        match selected {
            Some(protocol) => self.protocols.contains(&protocol),
            None => self.protocols.is_empty() || self.allow_absent,
        }
    }
}

pub(crate) fn open(bytes: &[u8]) -> Option<(Connection, Alpn, Option<Arc<ServerConfig>>)> {
    if bytes.len() > CONFIGURATION_LIMIT {
        return None;
    }
    let (header, fields) = bytes.split_at_checked(HEADER_LENGTH)?;
    if header[2..4] != [0, 0] {
        return None;
    }
    let first_length = u32::from_be_bytes(header[4..8].try_into().ok()?) as usize;
    let second_length = u32::from_be_bytes(header[8..12].try_into().ok()?) as usize;
    let (first, second) = fields.split_at_checked(first_length)?;
    if second.len() != second_length || first.is_empty() || (second.is_empty() && header[0] != 3) {
        return None;
    }
    let alpn = Alpn::parse(header[1])?;
    if header[0] == 2 && header[1] != 4 {
        let config = server(first, second, &alpn)?;
        let connection = Connection::Server(ServerConnection::new(Arc::clone(&config)).ok()?);
        return Some((connection, alpn, Some(config)));
    }
    let connection = match header[0] {
        1 if header[1] != 4 => client(first, second, &alpn, &[&rustls::version::TLS13])?,
        3 if matches!(header[1], 4 | 5) => client(
            first,
            second,
            &alpn,
            &[&rustls::version::TLS13, &rustls::version::TLS12],
        )?,
        _ => return None,
    };
    Some((connection, alpn, None))
}

fn client(
    identity: &[u8],
    pem: &[u8],
    alpn: &Alpn,
    versions: &[&'static rustls::SupportedProtocolVersion],
) -> Option<Connection> {
    let identity = ServerName::try_from(std::str::from_utf8(identity).ok()?)
        .ok()?
        .to_owned();
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let builder = ClientConfig::builder_with_provider(provider.clone())
        .with_protocol_versions(versions)
        .ok()?;
    let mut config = if pem.is_empty() {
        system_verifier(builder, provider)?
    } else {
        let mut roots = RootCertStore::empty();
        for cert in CertificateDer::pem_slice_iter(pem) {
            roots.add(cert.ok()?).ok()?;
        }
        if roots.is_empty() {
            return None;
        }
        builder.with_root_certificates(roots)
    }
    .with_no_client_auth();
    config.alpn_protocols = alpn.protocols();
    config.resumption = rustls::client::Resumption::disabled();
    Some(Connection::Client(
        ClientConnection::new(Arc::new(config), identity).ok()?,
    ))
}

#[cfg(target_os = "macos")]
fn system_verifier(
    builder: rustls::ConfigBuilder<ClientConfig, rustls::WantsVerifier>,
    provider: Arc<CryptoProvider>,
) -> Option<rustls::ConfigBuilder<ClientConfig, WantsClientCert>> {
    let verifier = rustls_platform_verifier::Verifier::new(provider).ok()?;
    Some(
        builder
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(verifier)),
    )
}

#[cfg(not(target_os = "macos"))]
fn system_verifier(
    _: rustls::ConfigBuilder<ClientConfig, rustls::WantsVerifier>,
    _: Arc<CryptoProvider>,
) -> Option<rustls::ConfigBuilder<ClientConfig, WantsClientCert>> {
    None
}

fn server(certificates: &[u8], key: &[u8], alpn: &Alpn) -> Option<Arc<ServerConfig>> {
    let certificates: Vec<_> = CertificateDer::pem_slice_iter(certificates)
        .collect::<Result<_, _>>()
        .ok()?;
    let mut keys = PrivateKeyDer::pem_slice_iter(key);
    let key = keys.next()?.ok()?;
    if keys.next().is_some() {
        return None;
    }
    let mut config =
        ServerConfig::builder_with_provider(Arc::new(rustls::crypto::ring::default_provider()))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .ok()?
            .with_no_client_auth()
            .with_single_cert(certificates, key)
            .ok()?;
    config.alpn_protocols = alpn.protocols();
    config.send_tls13_tickets = 0;
    Some(Arc::new(config))
}
