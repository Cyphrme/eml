//! The roots a sorted entry list defines, with no store involved.

use std::convert::Infallible;

use spine::Hasher;

use crate::error::Error;

/// The root of the tree that `entries` define, in every family of
/// `hashers`: what [`crate::Tree::root`] reports for a tree holding exactly
/// these entries. `entries` must be in ascending key order. An empty list
/// defines no tree, so it has no roots.
///
/// # Errors
///
/// [`Error::DuplicateFamily`], [`Error::KeyTooLong`].
pub fn fold<I, K, V>(
    entries: I,
    hashers: &[(u64, Box<dyn Hasher>)],
) -> Result<Vec<(u64, Vec<u8>)>, Error<Infallible>>
where
    I: IntoIterator<Item = (K, V)>,
    K: AsRef<[u8]>,
    V: AsRef<[u8]>,
{
    let _ = (entries, hashers);
    Err(Error::Corrupt {
        key: vec![],
        reason: "fold is not implemented",
    })
}
