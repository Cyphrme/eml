//! The error surface of the keyed tree.

use std::fmt;

/// Why an operation on a [`crate::Tree`] failed. `E` is the error of the
/// store the tree reads from or writes to.
#[derive(Debug)]
pub enum Error<E> {
    /// The key is already in the tree; use `set` to overwrite.
    DuplicateKey {
        /// The repeated key.
        key: Vec<u8>,
    },
    /// Entries handed over as ascending are not: this key is below the one
    /// before it. Repeated keys are [`Error::DuplicateKey`].
    Unsorted {
        /// The out-of-order key.
        key: Vec<u8>,
    },
    /// The key is longer than [`crate::MAX_KEY_LEN`].
    KeyTooLong {
        /// The refused key's length.
        len: usize,
    },
    /// The payload is longer than a record can carry.
    PayloadTooLong {
        /// The refused payload's length.
        len: usize,
    },
    /// The key is not in the tree, so there is no opening for it.
    KeyAbsent {
        /// The absent key.
        key: Vec<u8>,
    },
    /// The family is already registered.
    DuplicateFamily {
        /// The family's algorithm id.
        alg: u64,
    },
    /// The family is not registered.
    UnknownFamily {
        /// The family's algorithm id.
        alg: u64,
    },
    /// The root record lists a family for which no hasher was supplied.
    MissingHasher {
        /// The family's algorithm id.
        alg: u64,
    },
    /// The store failed.
    Store(E),
    /// A record read from the store is absent where the tree requires one,
    /// does not decode, or disagrees with the key it was read under.
    Corrupt {
        /// The record's key.
        key: Vec<u8>,
        /// What is wrong with it.
        reason: &'static str,
    },
}

impl<E: fmt::Display> fmt::Display for Error<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKey { key } => write!(f, "key {key:02x?} is already in the tree"),
            Self::Unsorted { key } => write!(f, "key {key:02x?} is below the key before it"),
            Self::KeyTooLong { len } => {
                write!(f, "key of {len} bytes exceeds {} bytes", crate::MAX_KEY_LEN)
            },
            Self::PayloadTooLong { len } => {
                write!(f, "payload of {len} bytes does not fit a record")
            },
            Self::KeyAbsent { key } => write!(f, "key {key:02x?} is not in the tree"),
            Self::DuplicateFamily { alg } => write!(f, "family {alg} is already registered"),
            Self::UnknownFamily { alg } => write!(f, "family {alg} is not registered"),
            Self::MissingHasher { alg } => {
                write!(
                    f,
                    "the root record lists family {alg} but no hasher was supplied for it"
                )
            },
            Self::Store(e) => write!(f, "store: {e}"),
            Self::Corrupt { key, reason } => write!(f, "corrupt record {key:02x?}: {reason}"),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for Error<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Store(e) => Some(e),
            _ => None,
        }
    }
}
