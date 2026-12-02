//! Record keys and encodings. Everything read back from the store passes
//! through the decoders here, which refuse anything the tree would not have
//! written: a record is an error, never a panic and never an empty node.

use crate::{BUCKET_CAPACITY, MAX_KEY_LEN};

/// Where the root record lives.
pub const ROOT_KEY: &[u8] = &[0];
const SHAPE: u8 = 1;
const DIGEST: u8 = 2;

/// The key of the shape record of the node stored at prefix `p`.
#[must_use]
pub fn shape_key(p: &[u8]) -> Vec<u8> {
    let mut k = Vec::with_capacity(1 + p.len());
    k.push(SHAPE);
    k.extend_from_slice(p);
    k
}

/// The key of family `alg`'s digest record of the node stored at `p`.
#[must_use]
pub fn digest_key(alg: u64, p: &[u8]) -> Vec<u8> {
    let mut k = digest_prefix(alg);
    k.extend_from_slice(p);
    k
}

/// A prefix of every digest key of family `alg` and of no other key.
#[must_use]
pub fn digest_prefix(alg: u64) -> Vec<u8> {
    let mut k = vec![DIGEST];
    k.extend_from_slice(&alg.to_be_bytes());
    k
}

/// One child of an interior node: the next key byte, the prefix its node is
/// stored at, and how many entries lie under it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Kid {
    pub byte: u8,
    pub prefix: Vec<u8>,
    pub count: u64,
}

/// A node's shape: a bucket's entries, or an interior node's own entry (the
/// one whose key equals the node's prefix) and children.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Shape {
    Bucket(Vec<(Vec<u8>, Vec<u8>)>),
    Interior {
        own: Option<Vec<u8>>,
        kids: Vec<Kid>,
    },
}

impl Shape {
    pub fn count(&self) -> u64 {
        match self {
            Self::Bucket(e) => e.len() as u64,
            Self::Interior { own, kids } => {
                u64::from(own.is_some()) + kids.iter().map(|k| k.count).sum::<u64>()
            },
        }
    }

    /// How many digests the node's digest record lists.
    pub fn arity(&self) -> usize {
        match self {
            Self::Bucket(e) => e.len(),
            Self::Interior { own, kids } => usize::from(own.is_some()) + kids.len(),
        }
    }
}

/// The root record: the registered families and each one's root digest, the
/// entry count, and the prefix the root node is stored at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Root {
    pub algs: Vec<u64>,
    pub count: u64,
    pub prefix: Vec<u8>,
    /// Aligned with `algs`; empty while the tree is.
    pub digests: Vec<Vec<u8>>,
}

/// Lengths are `u32`; the tree refuses a payload that would not fit
/// ([`crate::Error::PayloadTooLong`]), and keys, prefixes and digests are far
/// below it.
fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u32).to_be_bytes());
    out.extend_from_slice(b);
}

pub(crate) fn encode_root(r: &Root) -> Vec<u8> {
    let mut out = r.count.to_be_bytes().to_vec();
    put_bytes(&mut out, &r.prefix);
    out.extend_from_slice(&(r.algs.len() as u32).to_be_bytes());
    for (alg, d) in r
        .algs
        .iter()
        .zip(r.digests.iter().chain(std::iter::repeat(&Vec::new())))
    {
        out.extend_from_slice(&alg.to_be_bytes());
        put_bytes(&mut out, d);
    }
    out
}

pub(crate) fn encode_shape(p: &[u8], s: &Shape) -> Vec<u8> {
    let mut out = Vec::new();
    put_bytes(&mut out, p);
    match s {
        Shape::Bucket(entries) => {
            out.push(0);
            out.extend_from_slice(&(entries.len() as u32).to_be_bytes());
            for (k, v) in entries {
                put_bytes(&mut out, k);
                put_bytes(&mut out, v);
            }
        },
        Shape::Interior { own, kids } => {
            out.push(1);
            match own {
                Some(v) => {
                    out.push(1);
                    put_bytes(&mut out, v);
                },
                None => out.push(0),
            }
            out.extend_from_slice(&(kids.len() as u32).to_be_bytes());
            for k in kids {
                out.push(k.byte);
                put_bytes(&mut out, &k.prefix);
                out.extend_from_slice(&k.count.to_be_bytes());
            }
        },
    }
    out
}

pub(crate) fn encode_list(list: &[Vec<u8>]) -> Vec<u8> {
    let mut out = (list.len() as u32).to_be_bytes().to_vec();
    for d in list {
        put_bytes(&mut out, d);
    }
    out
}

type Res<T> = Result<T, &'static str>;

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n).ok_or("record ends early")?;
        self.0 = tail;
        Ok(head)
    }

    fn u8(&mut self) -> Res<u8> {
        self.take(1)?.first().copied().ok_or("record ends early")
    }

    fn u32(&mut self) -> Res<u32> {
        Ok(u32::from_be_bytes(
            self.take(4)?.try_into().map_err(|_| "record ends early")?,
        ))
    }

    fn u64(&mut self) -> Res<u64> {
        Ok(u64::from_be_bytes(
            self.take(8)?.try_into().map_err(|_| "record ends early")?,
        ))
    }

    fn bytes(&mut self) -> Res<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }

    /// An item count, refused when the bytes left cannot hold that many.
    fn count(&mut self, min_item: usize) -> Res<usize> {
        let n = self.u32()? as usize;
        if n.checked_mul(min_item)
            .is_none_or(|need| need > self.0.len())
        {
            return Err("count exceeds the record");
        }
        Ok(n)
    }

    fn done(&self) -> Res<()> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err("trailing bytes")
        }
    }
}

pub(crate) fn decode_root(b: &[u8]) -> Res<Root> {
    let mut r = Reader(b);
    let count = r.u64()?;
    let prefix = r.bytes()?.to_vec();
    let n = r.count(12)?;
    let (mut algs, mut digests) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for _ in 0..n {
        let alg = r.u64()?;
        if algs.last().is_some_and(|&last| last >= alg) {
            return Err("families are not in increasing order");
        }
        algs.push(alg);
        digests.push(r.bytes()?.to_vec());
    }
    r.done()?;
    if prefix.len() > MAX_KEY_LEN {
        return Err("root prefix is longer than a key");
    }
    if count == 0 {
        if !prefix.is_empty() || digests.iter().any(|d| !d.is_empty()) {
            return Err("an empty tree has a root");
        }
        digests.clear();
    } else if digests.iter().any(Vec::is_empty) {
        return Err("a family has no root digest");
    }
    Ok(Root {
        algs,
        count,
        prefix,
        digests,
    })
}

/// Decode the shape record of the node at `p`; everything the tree relies on
/// when it walks is checked here, so a walk cannot loop or leave `p`.
pub(crate) fn decode_shape(p: &[u8], b: &[u8]) -> Res<Shape> {
    let mut r = Reader(b);
    if r.bytes()? != p {
        return Err("record is for a different prefix");
    }
    let shape = match r.u8()? {
        0 => {
            let n = r.count(8)?;
            let mut entries: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(n);
            for _ in 0..n {
                let (k, v) = (r.bytes()?.to_vec(), r.bytes()?.to_vec());
                if !k.starts_with(p) || k.len() > MAX_KEY_LEN {
                    return Err("entry key is outside its bucket");
                }
                if entries.last().is_some_and(|(prev, _)| *prev >= k) {
                    return Err("entries are not in increasing key order");
                }
                entries.push((k, v));
            }
            if entries.is_empty() || entries.len() > BUCKET_CAPACITY {
                return Err("bucket size is out of range");
            }
            Shape::Bucket(entries)
        },
        1 => {
            let own = match r.u8()? {
                0 => None,
                1 => Some(r.bytes()?.to_vec()),
                _ => return Err("bad own-entry flag"),
            };
            let n = r.count(13)?;
            let mut kids: Vec<Kid> = Vec::with_capacity(n);
            for _ in 0..n {
                let kid = Kid {
                    byte: r.u8()?,
                    prefix: r.bytes()?.to_vec(),
                    count: r.u64()?,
                };
                let under = kid.prefix.get(p.len()).copied() == Some(kid.byte)
                    && kid.prefix.starts_with(p)
                    && kid.prefix.len() <= MAX_KEY_LEN;
                if !under || kid.count == 0 {
                    return Err("child is not under its node");
                }
                if kids.last().is_some_and(|prev| prev.byte >= kid.byte) {
                    return Err("children are not in increasing byte order");
                }
                kids.push(kid);
            }
            let shape = Shape::Interior { own, kids };
            if shape.count() <= BUCKET_CAPACITY as u64 || shape.arity() < 2 {
                return Err("interior node is a bucket or has a lone child");
            }
            shape
        },
        _ => return Err("unknown node tag"),
    };
    r.done()?;
    Ok(shape)
}

pub(crate) fn decode_list(b: &[u8]) -> Res<Vec<Vec<u8>>> {
    let mut r = Reader(b);
    let n = r.count(4)?;
    let list = (0..n)
        .map(|_| r.bytes().map(<[u8]>::to_vec))
        .collect::<Res<Vec<_>>>()?;
    r.done()?;
    Ok(list)
}
