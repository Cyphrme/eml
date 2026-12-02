//! The roots a sorted entry list defines, with no store involved, and the
//! grouping rule that [`fold`] and [`crate::Tree::rebuild`] share.

use std::convert::Infallible;

use spine::{Hasher, nary_mr};

use crate::error::Error;
use crate::{BUCKET_CAPACITY, MAX_KEY_LEN};

/// A group larger than a bucket, divided as the definition divides it: its
/// keys' longest shared prefix is `shared` bytes long, the entry whose key is
/// exactly that prefix (if any) is `own`, and the rest are runs under their
/// next key byte.
pub(crate) struct Split<'a, K, V> {
    pub shared: usize,
    pub own: Option<&'a V>,
    pub kids: Vec<(u8, &'a [(K, V)])>,
}

fn lcp(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

/// Divide `group`, ascending and of more than [`BUCKET_CAPACITY`] entries.
pub(crate) fn split<K: AsRef<[u8]>, V>(group: &[(K, V)]) -> Split<'_, K, V> {
    let shared = match (group.first(), group.last()) {
        (Some(first), Some(last)) => lcp(first.0.as_ref(), last.0.as_ref()),
        _ => 0,
    };
    let (own, mut rest) = match group.split_first() {
        Some(((k, v), tail)) if k.as_ref().len() == shared => (Some(v), tail),
        _ => (None, group),
    };
    let mut kids = vec![];
    while let Some((first, _)) = rest.first() {
        let d = first.as_ref().get(shared).copied();
        // Sorted keys with a common prefix are contiguous per next byte;
        // `max(1)` guarantees progress.
        let run = rest
            .partition_point(|(k, _)| k.as_ref().get(shared).copied() == d)
            .max(1);
        let Some((head, tail)) = rest.split_at_checked(run) else {
            break;
        };
        if let Some(d) = d {
            kids.push((d, head));
        }
        rest = tail;
    }
    Split { shared, own, kids }
}

/// Refuse what no tree can hold, and what is not ascending: the first
/// offending entry decides the error.
pub(crate) fn check<K: AsRef<[u8]>, V: AsRef<[u8]>, E>(entries: &[(K, V)]) -> Result<(), Error<E>> {
    let mut prev: Option<&[u8]> = None;
    for (k, v) in entries {
        let k = k.as_ref();
        if k.len() > MAX_KEY_LEN {
            return Err(Error::KeyTooLong { len: k.len() });
        }
        let v = v.as_ref();
        if u32::try_from(v.len()).is_err() {
            return Err(Error::PayloadTooLong { len: v.len() });
        }
        match prev.map(|p| p.cmp(k)) {
            Some(std::cmp::Ordering::Equal) => {
                return Err(Error::DuplicateKey { key: k.to_vec() });
            },
            Some(std::cmp::Ordering::Greater) => {
                return Err(Error::Unsorted { key: k.to_vec() });
            },
            _ => {},
        }
        prev = Some(k);
    }
    Ok(())
}

fn digest<K: AsRef<[u8]>, V: AsRef<[u8]>>(h: &dyn Hasher, group: &[(K, V)]) -> Vec<u8> {
    let list: Vec<Vec<u8>> = if group.len() <= BUCKET_CAPACITY {
        group.iter().map(|(_, v)| h.leaf(v.as_ref())).collect()
    } else {
        let s = split(group);
        s.own
            .map(|v| h.leaf(v.as_ref()))
            .into_iter()
            .chain(s.kids.iter().map(|(_, g)| digest(h, g)))
            .collect()
    };
    let refs: Vec<&[u8]> = list.iter().map(Vec::as_slice).collect();
    nary_mr(h, &refs)
}

/// The root of the tree that `entries` define, in every family of
/// `hashers`: what [`crate::Tree::root`] reports for a tree holding exactly
/// these entries. The roots are in increasing family order. An empty list
/// defines no tree, so it has no roots.
///
/// Pure and synchronous: no store is read, and the memory held is the
/// entries themselves.
///
/// # Errors
///
/// [`Error::DuplicateFamily`]; [`Error::KeyTooLong`] and
/// [`Error::PayloadTooLong`] as for an insert; [`Error::DuplicateKey`] for
/// a repeated key and [`Error::Unsorted`] for a key below its predecessor.
/// Entries are never sorted or deduplicated.
pub fn fold<I, K, V>(
    entries: I,
    hashers: &[(u64, Box<dyn Hasher>)],
) -> Result<Vec<(u64, Vec<u8>)>, Error<Infallible>>
where
    I: IntoIterator<Item = (K, V)>,
    K: AsRef<[u8]>,
    V: AsRef<[u8]>,
{
    let mut order: Vec<&(u64, Box<dyn Hasher>)> = hashers.iter().collect();
    order.sort_by_key(|(alg, _)| *alg);
    if let Some(alg) = order.windows(2).find_map(|w| match w {
        [a, b] if a.0 == b.0 => Some(a.0),
        _ => None,
    }) {
        return Err(Error::DuplicateFamily { alg });
    }
    let entries: Vec<(K, V)> = entries.into_iter().collect();
    check(&entries)?;
    if entries.is_empty() {
        return Ok(vec![]);
    }
    Ok(order
        .into_iter()
        .map(|(alg, h)| (*alg, digest(h.as_ref(), &entries)))
        .collect())
}
