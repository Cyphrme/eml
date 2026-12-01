//! A least-recently-used cache of records, bounded by the bytes it holds.
//! Bounded by size and not by count because a bucket's size varies with its
//! payloads.

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

#[derive(Debug, Default)]
pub(crate) struct Cache {
    capacity: usize,
    used: usize,
    tick: u64,
    map: HashMap<Vec<u8>, (u64, Arc<Vec<u8>>)>,
    /// Recency: the smallest tick is the next to go.
    order: BTreeMap<u64, Vec<u8>>,
}

fn weight(key: &[u8], value: &[u8]) -> usize {
    key.len() + value.len()
}

impl Cache {
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity,
            ..Self::default()
        }
    }

    /// Bytes held; never more than the capacity.
    pub fn size(&self) -> usize {
        self.used
    }

    pub fn get(&mut self, key: &[u8]) -> Option<Arc<Vec<u8>>> {
        let (tick, value) = self.map.get_mut(key)?;
        self.order.remove(tick);
        self.tick += 1;
        *tick = self.tick;
        self.order.insert(self.tick, key.to_vec());
        Some(Arc::clone(value))
    }

    /// Hold `value`, evicting the least recently used until it fits. A
    /// record larger than the whole cache is not held.
    pub fn put(&mut self, key: Vec<u8>, value: Arc<Vec<u8>>) {
        self.remove(&key);
        let w = weight(&key, &value);
        if w > self.capacity {
            return;
        }
        while self.used + w > self.capacity {
            let Some((_, oldest)) = self.order.pop_first() else {
                break;
            };
            if let Some((_, v)) = self.map.remove(&oldest) {
                self.used = self.used.saturating_sub(weight(&oldest, &v));
            }
        }
        self.tick += 1;
        self.order.insert(self.tick, key.clone());
        self.used += w;
        self.map.insert(key, (self.tick, value));
    }

    pub fn remove(&mut self, key: &[u8]) {
        if let Some((tick, v)) = self.map.remove(key) {
            self.order.remove(&tick);
            self.used = self.used.saturating_sub(weight(key, &v));
        }
    }

    /// Forget every record whose key begins with `prefix`.
    pub fn remove_prefix(&mut self, prefix: &[u8]) {
        let doomed: Vec<Vec<u8>> = self
            .map
            .keys()
            .filter(|k| k.starts_with(prefix))
            .cloned()
            .collect();
        for k in doomed {
            self.remove(&k);
        }
    }
}
