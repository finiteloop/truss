// Copyright Bret Taylor

//! The approved native lock identity at the end of signed image evidence.

use truss::digest::Digest;

use crate::host::{Import, Library};

const MARKER: &[u8; 8] = b"TRUSSN\0\x01";
const FOOTER_BYTES: usize = MARKER.len() + 32;

pub(crate) fn managed_import(import: Import) -> bool {
    matches!(import.library(), Library::LibTlsEngine)
}

pub(crate) fn append(evidence: &mut Vec<u8>, lock: Digest) {
    evidence.extend_from_slice(MARKER);
    evidence.extend_from_slice(lock.as_bytes());
}

pub(crate) fn split(evidence: &[u8]) -> (&[u8], Option<Digest>) {
    let Some((previous, footer)) = evidence.split_last_chunk::<FOOTER_BYTES>() else {
        return (evidence, None);
    };
    let Some(digest) = footer.strip_prefix(MARKER) else {
        return (evidence, None);
    };
    let lock = Digest::from_bytes(digest.try_into().expect("fixed native lock digest width"));
    (previous, Some(lock))
}
