# MODEL: Keyed Merkle Tree

<!--
  Design model for a keyed mutable Merkle tree: an ordered map from byte
  keys to payloads whose shape is a function of its key set alone, whose
  root for a small set is the plain canonical Merkle root over the sorted
  entries, and which carries one digest tree per hash algorithm over one
  shape. Its nodes persist through the repository's storage seam, with a
  bounded cache in memory. It replaced the positional mutable tree
  (`cmt`, since deleted). This document is the design record of the
  `canonical-kt` crate.
-->

**Status.** Approved and implemented in the `canonical-kt` crate; the
positional tree `cmt` it replaced is deleted. Revised after review, and
again to store its nodes instead of holding the whole tree in memory.
*Decided defaults* lists what earlier rulings settled; *For the
maintainer's review* lists what that revision added beyond any ruling.
The text below is the design as it was reviewed, and speaks of `cmt` as
it stood then.

**Audience.** Engineers working on this repository or on a protocol that
keeps mutable state in a Merkle tree. Familiarity with
[`architecture.md`](../architecture.md) is assumed: the Spine, its
canonical fold `nary_mr` with promotion and collapse, and the `Hasher`
seam.

**Answer.** The mutable tree becomes a map from byte keys to payloads, kept
in key order. Entries that share a key prefix are grouped. A group of at
most `b = 256` entries is one node whose digest is the canonical Merkle
root over its entries in key order. A larger group is split by its next
key byte into child groups, and its digest is the canonical Merkle root
over its non-empty children in byte order. That is a trie whose leaves are
buckets, a *b-trie* in the literature. Its shape depends only on which
keys are present, so a set of entries has exactly one root, whatever order
it was built in. Every set of at most 256 entries hashes exactly as a flat
sorted list does today. Changing one entry rehashes its bucket and the
nodes above it, not the tree.

The tree gives a root and lookup by key. A proof from it shows that a
value is under a root, and nothing more. Hashing is untagged, as
everywhere in this repository, and stays so.

The tree is not held in memory. Each node is a record in the store, under
a key that says where the node sits. A change reads the nodes on one path,
returns the changed nodes as a batch, and writes nothing; applying the
batch persists it in one atomic write, and dropping it discards the
change. Memory holds a bounded cache of recently used nodes. Opening a
tree reads one record. The tree rule is this document's own; the storage
machinery around it follows what production keyed trees do, cited in
*Storage: what working code does*.

---

## Part I — Plain reading

### Why the positional tree is being replaced

`cmt` addresses a cell by its position `0..len`. A consumer that keeps a
*sorted set* in it, for example the public keys of an identity sorted by
thumbprint, has to give every element a position. Inserting or removing
one element moves every later element, and every node above a moved leaf
must be rehashed. The cost is linear in the size of the set, and it comes
from the shape, not from the implementation: the root is a function of the
sequence.

The practical result is that the one consumer of the mutable tree does not
mutate it. It rebuilds each tree from its leaves on every use, sorts the
leaves itself, and converts leaves between hash algorithms itself. The
tree library is used as a hash function over a list.

Two facts about `cmt` as it stands make the case sharper. Its overwrite is
documented as `O(log n)`, but `recompute_path` first calls
`shape::build(len, arity)`, which allocates a node for every leaf
(`cmt/src/tree.rs`, `cmt/src/shape.rs`), so the work grows linearly with
the tree. Its append calls `recompute_full` for every algorithm.

### What a keyed tree changes

A keyed tree addresses an entry by its key. Where an entry sits is decided
by the key's bytes, so adding or removing another entry does not move it.
Only the group the changed entry falls in, and the groups containing that
group, are rehashed.

### What stays the same

- The fold. Every node digest is `spine::nary_mr` over an ordered list of
  child digests: a lone child is promoted, equal children collapse,
  otherwise the children are concatenated and hashed.
- The `Hasher` seam. The application decides what a leaf digest is under
  each algorithm.
- One copy of the data and one digest tree per algorithm beside it.
- The storage seam. Nodes go through the `Storage` trait the append-only
  log already uses, and its fjall and git backends, with one addition
  (see *The store seam*).
- The append-only log, its seals, snapshots and proofs. None of it is
  touched.

### What is given up

- **Sealing a mutable tree into a log.** `cmt` can be frozen into the
  frontier of an append-only log without the data and with the same root,
  because the two share a positional shape. A keyed tree cannot. Its
  entries can be appended to a new log in key order by a party that holds
  them, and the log has a new root. The maintainer has accepted this.
- **Non-membership proofs.** `cmt` proves absence as inclusion of the null
  constant at a position. A keyed tree has no null positions, and no key
  enters a hash. This design promises none.
- **Positional access.** There is no "cell 5". An application that needs a
  sequence uses the log.

---

## Part II — The design

### Prior art

| Structure | What fixes its shape | Why it is or is not used here |
| :-- | :-- | :-- |
| Position-indexed tree (RFC 9162; Crosby and Wallach 2009; `cmt`) | Leaf position | Mid-sequence change is linear |
| Sparse Merkle tree (Laurie and Kasper 2012; Dahlberg, Pulls, Peeters 2016) | Bits of the key | One entry per leaf: a small set is not a flat list, so today's roots would change |
| Patricia or radix trie (Morrison 1968; the Merkle Patricia trie) | Key digits, with single-child paths compressed | Same: two keys sharing a first digit form a sub-node |
| Merkle search tree (Auvolat and Taïani 2019) | A hash of each key picks its level | A small set is one node only with some probability |
| Prolly tree (Noms, Dolt) | Content-defined chunk boundaries | Same as the Merkle search tree |
| Merkle B+ tree (Li, Hadjieleftheriou, Kollios, Reyzin 2006), authenticated skip lists | Insertion history | Two histories of one set give two roots |
| **b-trie**: a trie whose leaves hold up to `b` keys (Flajolet 1983; Knessl and Szpankowski 2000) | Key digits and the number of keys under each prefix | **Chosen.** Shape is a function of the key set; every set of at most `b` keys is one node |

The requirement that decides it is property 1. Of the shapes that give one
root per key set, only a trie with bucket leaves guarantees that *every*
small set is a single flat node. The others make it likely, not certain.

What is and is not prior art here should be plain. The b-trie is a
textbook structure. The burst trie (Heinz, Zobel, Williams 2002) is its
use as a string index: a container that reaches capacity is split into a
trie node and child containers. This design needs the rule in both
directions: a prefix is a bucket exactly when at most `b` keys lie under
it, so a group that shrinks to `b` becomes a bucket again. **No
authenticated structure in production use was found that has property 1.**
The hashed b-trie with flat bucket roots is new in this document.

This repository's own models already require the rest. The fold-closed log
model serves lookup by identity with "a keyed tree whose shape is a
function of its key set" ([`fold-closed-log.md`](fold-closed-log.md),
Proposition 4.6). The query-proofs model states why: "an
insertion-order-dependent tree admits two honest roots for one key set,
and attribution collapses" ([`query-proofs.md`](query-proofs.md), Remark
5.6). The architecture identifies promotion with "the path compression a
PATRICIA / radix trie performs" and notes that sparse-map designs apply
null collapse and lone-child promotion to reach a canonical root.

### Definitions

- An **entry** is a pair `(key, payload)`. Keys are byte strings of at
  most 255 bytes, unique within a tree; a longer key is refused. Payloads
  are opaque bytes.
- **Key order** is lexicographic byte order; a key that is a proper prefix
  of another sorts first.
- For a byte string `p`, `G(p)` is the set of entries whose key begins
  with `p`. `G(ε)` is the whole tree.
- `b = 256` is the **bucket capacity**. Digits are bytes, so a node has at
  most 257 children: one for a key that ends at `p`, and one per next byte.
- A **family** is one registered hash algorithm with its `Hasher`.

**The shape.** For a prefix `p` with `G(p)` non-empty:

- `p` is a **bucket** if `|G(p)| <= b`;
- otherwise `p` is an **interior node**, with one child for each non-empty
  `G(p·d)`, in byte order, preceded by the entry whose key equals `p` if
  there is one.

**The digest**, for a family with hasher `h`:

- `leaf(e) = h.leaf(payload(e))`;
- for a bucket, `D(p) = nary_mr(h, [leaf(e) for e in G(p) in key order])`;
- for an interior node, `D(p) = nary_mr(h, [child digests in order])`;
- the **root** is `D(ε)`. An empty tree has no root.

Both are definitions over the set of entries. Nothing in them refers to
the order in which entries arrived.

**What the root commits to.** Keys order the entries and decide the
grouping. They are not hashed. The root is therefore a function of the
payloads in key order under the shape the keys give. Two different key
sets can share a root: `{01: x, 02: y}` and `{A001: x, B7: y}` do. And
because `nary_mr` collapses equal children, `{k1: P, k2: P}` and `{k1: P}`
share one too. Both are consequences of the fold as it is, not additions.

### The reference

Every property below that compares a root is checked against one
**reference**: a function in the test code, written directly from the
definitions above, that takes a sorted map and returns `D(ε)` by
recursion (collect `G(p)`; if it has at most `b` entries fold its leaves,
otherwise partition by next byte and fold the children). It is about
thirty lines, shares no code with the crate, and is the oracle at every
size, including 256, 257 and keys that are prefixes of other keys. Without
it, a tree with a wrong split rule would agree with its own from-scratch
builder and pass.

### The properties

Each property is stated with the evaluator that checks it. The evaluators
are the tests the implementation is written against, before the code.

#### 1. Root compatibility

*Property.* For every tree of at most `b` entries and every family, the
root equals `nary_mr` over the entries' leaf digests in key order.

This holds by the definition: such a tree is one bucket. It is the
canonical root algorithm of the consumer this work is for: "Collect
component digests ... Empty components are omitted", "Sort
lexicographically (byte comparison)", "Promote without hashing if only one
digest component exists", "Collapse if all children are of equal value",
then hash. It is also what `cmt` produces at arity 256 for up to 256
cells, and at arity 2 for two.

*Evaluators.*

- A property test: for random entry sets of size 1 to `b` and one to three
  families, the root equals `nary_mr` over the sorted leaf digests.
- A differential against `cmt` while both existed: same entries in key
  order, same hasher, same root, for sizes 1 to 256. It was dropped with
  `cmt`; the property test above covers the same claim.
- In the consumer: its golden corpus regenerates with no changed vector.

*What changes.* A tree of more than 256 entries has a root different from
the positional tree's and from a flat hash. The consumer's corpus has no
such tree today. Real key and data trees can pass 256, so the consumer
needs vectors above 256 before those roots are relied on.

#### 2. One shape for every family

*Property.* The shape is a function of the keys alone. It does not depend
on any family's digests, on which families are registered, or on the order
in which they were registered.

It holds because the shape reads key bytes and counts entries, nothing
else. Shapes that place a key by a hash of it need to choose a hash; this
one needs none.

*Evaluator.* A property test: for any entry set and any sequence of family
additions and removals, the node structure is identical, and each family's
root equals the reference computed with that family alone.

#### 3. Promotion and collapse

*Property.* An interior node with a single child has that child's digest.
A node whose children are all equal has that value. Both follow from
`nary_mr` and add nothing to it.

Promotion means a shared prefix costs no hash: when every entry under `p`
shares its next byte, `p` has one child and nothing is computed for it.

*Evaluator.* A property test: prepending the same bytes to every key of a
tree leaves every family's root unchanged.

#### 4. Stable placement

*Property.* Where an entry sits is decided by its key. The path from the
root to an entry is the sequence of key bytes at which branching occurs,
ending in its bucket. A change to another entry alters that path only if
it moves a prefix of this key across the bucket capacity.

This is a statement about placement. What a proof establishes is stated
in *What a proof shows*.

*Evaluators.* After inserting or removing a key that shares no branching
node with `k`, the nodes on `k`'s path are the same nodes. After a change
that takes a prefix of `k` from 256 entries to 257, or back, `k`'s path
changes at exactly that prefix and nowhere else.

#### 5. One root per key set

*Property.* Two trees holding the same entries under the same families
have the same roots, whatever sequence of operations produced them.

*Evaluator.* A metamorphic test: apply one set of insertions and removals
in many random orders, with keys added and removed again in between, and
compare roots and node structure. A model-based test: after any sequence
of operations the tree agrees with a plain sorted map on membership, and
its root equals the reference over that map.

#### 6. Keys and payloads

*Property.* Keys are unique. Inserting an existing key is an error;
`set` on an existing key is the overwrite. The tree never derives a key.

*Equal payloads* under different keys are legal. They fold as `nary_mr`
says, so a node whose children are all equal has that value, and the root
then does not say how many entries produced it. An application that needs
the root to determine the entry set must give its entries distinct leaf
digests.

*Evaluator.* A test that pins both: the error on a repeated key, and the
shared root of `{k1: P, k2: P}` and `{k1: P}`.

#### 7. Families

*Property.* A family is registered or it is not. Registering one computes
its digests for every existing node. Removing one discards them. A removed
family has no root and costs nothing on later changes. There is no
timeline: a mutable tree has no notion of a position at which an algorithm
started.

This is `cmt`'s bulk registration, plus the removal `cmt` lacks. What is
not carried over is `add_algorithm_at`, which registers a family for one
cell only: a family covers every node or none (see *Decided defaults*).

Both walk every node, so neither fits in one batch held in memory.
Registering writes the family's digest records in bounded batches and
then, in a last atomic write, lists the family in the root record; until
that write the family does not exist. Removing does the reverse: one
atomic write takes the family out of the root record, then its records
are deleted in bounded batches. A crash in between leaves records no root
record names; they are never read, and the next registration or removal
of that family overwrites or deletes them.

*Evaluator.* A property test: after any sequence of family additions and
removals, each registered family's root equals the reference, and an
instrumented hasher for a removed family is never called again.

#### 8. A change is a batch

*Property.* A change reads the store and writes nothing. It returns the
new roots and a **batch**: the node records to put, the node keys to
delete, and the new root record. Dropping the batch discards the change.
Applying it persists the change in one atomic write. That is one
mechanism for both, as in Jellyfish Merkle Tree, whose `put_value_set`
returns the new root hash with a `TreeUpdateBatch` and leaves the write
to the caller (`jmt` `src/tree.rs:348-360`, `src/writer.rs:129-133`).

A further change can be made on top of a batch that has not been applied.
Lookups then read the batch first, then the cache, then the store, the
order of Jellyfish's `TreeCache` (`jmt` `src/tree_cache.rs:224-234`). The
consumer applies several changes that may be refused as a whole: it
chains them on one batch and applies or drops the result.

A batch names the root record it was computed from. Applying it against
a store whose root record differs is refused and writes nothing, so a
batch computed from a stale state cannot land.

*Evaluators.* Isolation: after any changes returned as a batch and
dropped, the store's records are byte-identical and the tree's roots and
membership are unchanged. Equivalence: applying the batch and reopening
from the store with an empty cache gives the reference's roots and
membership. Size: a one-entry change puts at most one record per node on
its path per family plus the children of one split, and reads no record
off that path. Staleness: of two batches computed from one root, the
second to be applied is refused.

#### 9. Bounded memory

*Property.* Nothing the tree holds in memory grows with the number of
entries. Resident memory is at most the cache's capacity plus the batch
being built, and a batch is bounded by one path and one split per change
in it. Opening a tree reads the root record and nothing else; nothing is
rebuilt on load.

*Evaluator.* With a counting store and a fixed cache capacity, for trees
of 1,000, 16,000 and 65,536 entries: opening reads one record; a
one-entry change reads at most the bound of property 8; the cache's
reported size never passes its capacity; the three sizes give the same
resident bound. The same operations with cache capacity zero give the
same roots and membership.

#### 10. A failed write changes nothing

*Property.* The batch, the root record and the consumer's own writes in
the same call land together or not at all. After a write that fails at
any point, the store holds the state before it.

This is the storage trait's existing rule ("all-or-nothing semantics: a
crash between any two ops ... must leave no partial state") applied to
the new operations. The root record goes in the same batch as the nodes,
as merk writes its root key in the same `WriteBatch`
(`merk` `src/merk/mod.rs:366-372`).

*Evaluator.* Three tests close it:

- each backend's `keyed_conformance`: a failed `ExpectKeyed` fails the
  whole `apply`, log operations included, on memory, fjall and git;
- `a_failed_apply_leaves_no_trace_and_a_success_is_cached`: a write that
  fails leaves the store and the tree as they were;
- `bad_records_are_errors_not_empty_nodes`: a record that does not
  decode or disagrees with its key is an error.

Each backend's write atomicity is its library's guarantee (the memory
store's validate-then-apply, fjall's `WriteBatch`, git's single
reference swap); the tests check the contract, not a crash at every
point. The cache holds raw record bytes, decoded on use, which keeps its
byte bound exact.

### Storage: what working code does

The tree rule above has no production precedent (see *Prior art*). The
machinery that stores a keyed Merkle tree does, and this design takes it
from code that was read. Paths are in each project's repository.

| Problem | What the code does | Taken here |
| :-- | :-- | :-- |
| What a node is called in the store | Jellyfish: `NodeKey { version, nibble_path }` (`src/node_type.rs:51-56`). go-ethereum's path scheme: the trie path prefix (`trie/trie.go:774-780`). merk: the node's own key (`src/tree/walk/fetch.rs:8-9`) | The prefix `p` of the definitions. A change overwrites the record in place |
| Loading only what a change touches | go-ethereum keeps children as `hashNode` placeholders resolved on demand (`trie/trie.go:763-780`). merk has `Link::Reference` beside `Link::Loaded` (`src/tree/link.rs:14-44`) | A child is a reference until it is read |
| The store seam | Read by byte key; write one batch of puts and deletes. go-ethereum's `writeNodes` deletes and writes into one batch (`triedb/pathdb/flush.go:41-57`); merk likewise (`src/merk/mod.rs:354-395`) | `get`, and put, delete and the root record in one atomic `apply` |
| Discarding a refused change | Jellyfish returns the batch and writes nothing (above) | Property 8 |
| A cache of hot nodes | IAVL: an LRU counted in nodes, filled after commit, "to ensure that we do not have a period where the tree and the cache differ" (`nodedb.go:382`, `cache/cache.go:30-60`). go-ethereum: a fixed-size clean cache. Dolt: a striped LRU (`go/store/prolly/tree/node_cache.go:30-135`) | A bounded LRU, filled after a successful apply |
| Old versions | Jellyfish and IAVL keep versions for historical reads and prune them; merk keeps the latest only | Latest only: no version in a key, nothing to prune |

Three departures from that code, each with its cause:

- No key and no type tag enters a hash. All three hash a key or a typed
  encoding. Here the canonical root is the fold over children as they
  are, and hashing is untagged by ruling.
- Several hash families over one shape. None of them has more than one.
  A node's shape is stored once and its digests once per family.
- Split and merge are not separate code (see *Implementation control*).
  merk and go-ethereum write them separately.

#### Node records

A node is stored where it branches. A run of prefixes that each have a
single child is not stored; the reference to the child names the prefix
at which branching resumes. This is the compression a PATRICIA trie
performs, and it is where promotion already puts the digest.

| Record | Key | Value |
| :-- | :-- | :-- |
| Root | a reserved key | the registered families and each one's root digest; the entry count; the root node's prefix |
| Shape of a bucket | `shape`, `p` | its entries in key order: key and payload |
| Shape of an interior node | `shape`, `p` | for each child in order: its next byte, the prefix its node is stored at, and its entry count; and the entry whose key is `p`, if any |
| Digests | `digest`, family, `p` | the ordered list `nary_mr` folds for this node under this family: leaf digests for a bucket, child digests for an interior node |

The digest record holds the node's children, not the node's own digest,
so recomputing a node after one child changed reads one record, replaces
one digest and folds. A node's own digest lives in its parent's record,
and the root's in the root record. Entry counts are kept so that a merge
is detected without reading the children: an interior node whose counts
sum to at most `b` becomes a bucket.

Records are read from the store, which is a boundary: a record that does
not decode, or that disagrees with the key it was read under, is an
error, never a panic and never an empty node.

#### The store seam

The storage trait today holds a log and nothing else. Its reads are by
position (`get_leaf(index)`, `get_node(alg_id, left, height)`), and every
write operation appends at the current count or changes algorithm
metadata (`polydigest/src/storage.rs`, `WriteOp`). There is no read by
key, no overwrite and no delete, so it cannot hold a keyed node as it is.
The addition is the smallest that can:

- one read: `get_keyed(&self, key: &[u8])`, returning the record or
  `None`;
- three operations in `WriteOp`, applied in the same atomic `apply` as
  every other: `PutKeyed { key, value }`, `DeleteKeyed { key }`, and
  `ExpectKeyed { key, value }`, which fails the whole `apply` if the
  record under `key` is not `value` (`None`: absent). The trait already
  requires an error "when a variant's precondition is violated";
  `ExpectKeyed` is how a batch is held to the root record it was computed
  from.

Putting them on the existing trait, not a second one, is what lets a
consumer write its tree changes and its log append in one atomic call.

The backends:

- **Memory** (`polydigest`): an ordered map of keyed records beside the
  leaves and nodes.
- **Fjall** (`storage-fjall`): a fourth keyspace beside `eml_leaves`,
  `eml_nodes` and `eml_metadata`, under the same scope prefix, written in
  the same `WriteBatch`; `drop_scope` clears it too.
- **Git** (`storage-git`): a `keyed/` subtree whose path is derived from
  the record's key alone, as nodes and leaves are today; a delete removes
  the path in the same commit. The specification
  [`storage-git.md`](../specs/storage-git.md) gains that layout.

The tree crate does not depend on the storage trait. It defines a read
seam of its own with the one read it needs and returns batches as data,
the way the log engine reads through `cml::NodeReader` and leaves writes
to its caller. `polydigest` adapts `Storage` to that seam: `Namespaced` keeps each
tree's records under a prefix-free namespace and turns a batch into one
`apply` of `WriteOp`s led by an `ExpectKeyed` on the root record. It
holds the store exclusively and is both reader and sink, so the tree's
family registration takes that one handle.

#### The cache

A least-recently-used cache of decoded records, bounded by the total size
of the records it holds, with a capacity set by the consumer. It is
bounded by size and not by count, as IAVL's is, because a bucket's size
varies with its payloads. Records read from the store enter it. Records
from a batch enter it only after the apply that wrote them has
succeeded. It is a cache: with capacity zero the tree gives the same
answers.

### Depth and cost

`n` entries, `L` branching nodes on the path to a key, digests of width
`w`.

**The bound.** `L` is at most the key length, so at most 255. That is
under the Spine's limit of 256 steps per proof path. Promoted single-child
levels cost no hash but an implementation must not allocate a node per
byte of shared prefix.

| Operation | Hash calls per family | Digests hashed per family |
| :-- | :-- | :-- |
| Change one entry | `L + 1` | at most `b + 257·L` |
| Change that splits or merges a bucket | at most `258 + L` | at most `2b + 257·L` |
| Root | 0 (read) | 0 |
| Register a family | one per node | `n` plus one per child |
| Remove a family | 0 | 0 |
| Drop a batch | 0 | 0 |

Store operations, with `F` families and nothing cached: a one-entry
change reads and puts at most `(L + 1)(1 + F)` records. A split puts at
most `258(1 + F)`. A merge reads the shapes of at most 257 children and
deletes their records. Registering or removing a family touches one
record per node, in bounded batches. Opening reads one record.

**Uniform keys.** For keys that are digests, `L` is about
`log256(n / b)`. Models of the shape with uniform 32-byte keys gave, per
change, about 170 digests at 257 entries, 280 at 4,096 and 460 to 490 at
65,536, with at most two branching levels.

**Chosen keys.** `L` does not stay logarithmic if keys are chosen to
defeat it. A chain in which each level holds 255 keys that leave the chain
and one group of more than 256 that continues gives one branching level
per key byte. Models gave 2,225 digests per change at 8 levels (2,340
entries) and 12,465 at 48 levels (12,540 entries). So the worst case is
linear in `n` up to a ceiling of about `257 × key length` digests: about
16,500 for 64-byte keys. Only whoever chooses the keys can do this. In the
motivating consumer that is the principal itself, through its nonces and
the timestamp of its own actions; a server holding that principal pays the
cost.

**Tests.** The implementation carries these as tests with a counting
hasher, at sizes up to at least 65,536:

- uniform keys: the table's bounds;
- a long shared prefix: no hash and no node per shared byte;
- keys that are prefixes of other keys, of mixed lengths;
- the chain above: cost within the ceiling;
- oscillation across 256 and 257 entries under one prefix: each step
  costs at most one bucket;
- with a counting store: the record counts above.

### Implementation control and size

Every mutation recomputes the node for the touched prefix from the
definition (`G(p)` and the bucket rule). Split and merge are not separate
code paths; they are what the definition gives on either side of `b`.
That sentence is the maintainability control: case analysis of split
against merge is where this structure would grow.

Expected source size, excluding tests. These are estimates made before
any code.

- The tree crate: about 1,650 lines (nodes and the update over an
  overlay, 450; record encoding and checking, 200; per-family digests and
  the fold, 200; family registration and removal in bounded batches, 150;
  the cache, 120; lookup, iteration and errors, 230; the remainder
  documentation). The earlier estimate, for a tree held in memory, was
  1,100. The stop line for the crate is `cmt`'s 1,413 lines plus half,
  about 2,100; the margin is now about 450 lines.
- The store seam, outside the crate: about 380 lines (the trait and the
  memory backend, 140; fjall, 90; git, 150). It is counted separately,
  with its own stop line of 600.

### How the motivating consumer would key its components

This is the consumer's decision. It is shown because it is what property
1 has to serve, and because review found the conditions under which it
holds.

| Component | Entries | Key |
| :-- | :-- | :-- |
| Key tree | key thumbprints and nonces, sorted together | the digest bytes |
| Auth, state and principal trees | a few named children, then nonces sorted | one byte for the role (`0x00`, `0x01`), then `0x02` followed by the nonce |
| Data tree | signed actions, "sorted by `now` and secondarily `czd`" | `now` as eight big-endian bytes, then the action digest |
| Data tree nonce | at most one, sorted last | `0x7fffffffffffffff`, then the nonce |

Conditions:

- **`now` is never negative.** Big-endian two's complement puts negative
  values after positive ones. The consumer refuses `now < 1` when it
  admits an action; its key builder should take a type that cannot be
  negative, so the order does not rest on a distant check.
- **Role order.** The role bytes reproduce the order the consumer's code
  uses today: the named children in the order its formulas list them, then
  nonces. Its specification says "Sort lexicographically ... unless sort
  order is otherwise defined". Whether the formula order counts as defined
  is an open question for that specification's author. This design follows
  the code and inherits the question.
- **Roles are not bound by the root.** The root does not say which role a
  child holds. "The second child is the commit root" is true only while
  the first role is always present. The consumer keeps that true by its
  own rules; a role that may be absent beside one that may be present
  would make the reading ambiguous.
- **Two data-root differences.** The consumer's present data root is a
  flat hash that does not collapse equal components and that hashes a lone
  nonce where it would promote a lone action. `nary_mr` collapses and
  promotes. Neither state is reachable today: no caller passes a nonce,
  and action digests are distinct. The claim "unchanged up to 256 actions"
  holds under those two conditions.
- **Equal entries.** A flat list can hold one digest twice; a map cannot
  hold one key twice. The known case is a nonce equal to a thumbprint in
  the key tree. The rule proposed: the second to arrive is refused as a
  duplicate, at the consumer's edge, with a typed error. That covers a
  nonce equal to a held or revoked thumbprint, and a new key whose
  thumbprint a nonce already holds. The second case means a principal can
  block one of its own future keys by planting that nonce; it can remove
  the nonce to unblock it. The state `H(t‖t‖x)` then never arises.

### What a proof shows

Decided by the maintainer; not open.

Hashing is untagged: no type byte, prefix or key enters a hash input. So
a value an owner chose can equal the digest of a node, and a proof cannot
tell an entry from a node, or say at which key a value sits. That is a
known and accepted consequence of leaves that are deliberately not
distinguished from one another. It is not a defect of this tree, and no
tag is added to remove it.

The contract is therefore narrow. **A proof shows that a value is under a
root, and nothing more.** It does not show that the value is an entry,
what kind of entry it is, or its key.

Any claim about a typed member is the consumer's to verify from the typed
member itself. A consumer that must convince a third party that a key or
a signed message belongs to a state gives the member as its typed value,
and the verifier checks that value by its own rules (a key is a valid
key, a message verifies under its signature), computes the digests from
it, recomputes each level from the disclosed children with the tree's own
rule, and compares the result with the root it trusts. It takes no shape
and no intermediate digest from the prover. The motivating consumer's
verifiers already work this way.

### Decided defaults

Each of these was open in an earlier revision and is settled by a ruling
of the maintainer or by the consumer's specification.

- **The data tree is the principal's choice, and defaults to this tree.**
  The consumer's specification leaves the structure open: "Principal may
  construct DT in append only mode. Nodes may represent ... Sorted Merkle
  Maps, Merkle Patricia Tries ... Sparse Merkle Trees". It fixes the
  order: "DR is sorted by `now` and secondarily `czd`" (§3.7.7). The
  default is this tree keyed by `now` then the action digest, as in the
  table above. It is stored, so it is not held in memory and not rebuilt
  on load, which is what the maintainer asked of a tree that grows with
  every action.
- **Hashing is untagged.** See *What a proof shows*.
- **A family exists or it does not.** There are no per-node null digests
  and no family registered for a single entry. The maintainer's words:
  "there is only it exists or it doesn't."
- **Equal keys are refused**, with a typed error, as property 6 states.
- **The crate is `canonical-kt`, library name `ckt`.** Both names were
  free on crates.io when checked.

### For the maintainer's review

This revision adds three things no ruling covers. The design is not
approved until they are.

1. **The storage trait gains a read and three operations**, and both
   backends and the git storage specification change with it (*The store
   seam*). It is a change to a trait every log user implements.
2. **Family registration and removal are not one atomic write.** They
   are bounded batches closed by one atomic write of the root record
   (property 7), because one batch for the whole tree would hold the
   whole tree in memory.
3. **Size.** The crate's estimate leaves about 450 lines under its stop
   line, and the store seam is a second piece of work of about 380
   lines.

### Considered and not taken

**A positional tree at arity 256 over sorted entries, with an index.**
Keep `cmt`, hold entries sorted, add an ordered index for lookup by key,
and fix its append. Roots up to 256 entries are identical by construction,
the Spine's existing proofs and verifier apply with a trusted shape, and
there is no new crate. A mid-sequence insert rehashes about
`(n − i) / 256` nodes: about 128 hashes of 256 digests at 65,536 entries,
against two here. It loses stable placement and the cost on large sets.
Which is simpler depends on the largest set: the key tree is capped at
256 today and only the data tree is unbounded. The maintainer has chosen
a keyed tree; this is recorded so the choice is visible.

### Out of scope

- Sealing, filling or converting a keyed tree to a log.
- Versions of a tree, historical reads and pruning. The store holds the
  latest state.
- More than one writer of a tree at a time. The storage trait's `apply`
  takes exclusive access; `ExpectKeyed` refuses a stale batch.
- Non-membership, range and consistency proofs.
- Any change to `spine`, `cml` or the log driver.
- A binding root over families for the keyed tree, unless moving this
  repository's own users onto it shows one is used.

### What followed in this repository

- The storage trait and its three backends gained keyed records, with the
  conformance suite extended to them (see property 10's evaluator).
- A new crate, `canonical-kt`, holds the tree, written against the
  evaluators above.
- `polydigest`'s mutable wrapper and `emt` were removed, not rebuilt on
  it: the keyed tree has no proofs and no binding root over families. `seal`
  on a mutable tree, `FillKind` (whose only other variant was `Emt`),
  `rebalanced_skeleton` and `rebalanced_bag` were removed with their
  tests and examples.
- `cmt` was deleted.
- `Tree::opening(store, key, alg)` returns the digest lists along a
  member's path, bucket first and root node last, so a verifier recomputes
  the root with `nary_mr` from the member's leaf digest. It is a read; there
  is still no proof type and no absence opening, and an absent key is
  `KeyAbsent`.
- `add_family` and `remove_family` take one handle that reads and writes,
  not a reader and a sink, because a `Storage` namespace is one exclusive
  borrow and cannot be both at once.
- `fold(entries, hashers)` returns the roots a sorted entry list defines,
  with no store and no `async`: the definition as a function, for a
  verifier that holds the entries and not the tree. `Tree::rebuild(store,
  entries)` writes that same definition into the store, replacing the old
  tree, as one batch in one atomic write through one handle. The batch
  deletes every record of the old tree and puts every record of the new
  one, so a failed write leaves the store as it was. Both refuse entries
  that are not strictly ascending instead of sorting them.
- `NaryMerkleLog::commit_with(staged, batches)` writes a log append and any
  number of namespaced batches in one `Storage::apply`: the append's ops,
  then each batch's root guard, puts and deletes, so the log and the trees
  advance together or not at all.

### References

Not every source was read in full for this document. Flajolet 1983,
Laurie and Kasper 2012 and Morrison 1968 are cited from their abstracts or
from secondary accounts; the burst-trie paper could not be opened and is
cited only for splitting a container at capacity.

- Auvolat, A. and Taïani, F. *Merkle Search Trees: Efficient State-Based
  CRDTs in Open Networks*. SRDS 2019.
- Crosby, S. and Wallach, D. *Efficient Data Structures for
  Tamper-Evident Logging*. USENIX Security 2009.
- Dahlberg, R., Pulls, T., Peeters, R. *Efficient Sparse Merkle Trees*.
  NordSec 2016.
- Flajolet, P. *On the Performance Evaluation of Extendible Hashing and
  Trie Searching*. Acta Informatica 20, 1983.
- Heinz, S., Zobel, J., Williams, H. *Burst Tries: A Fast, Efficient Data
  Structure for String Keys*. ACM Transactions on Information Systems
  20(2), 2002.
- Knessl, C. and Szpankowski, W. *A Note on the Asymptotic Behavior of the
  Heights in b-Tries for b Large*. Electronic Journal of Combinatorics 7,
  2000.
- Laurie, B. and Kasper, E. *Revocation Transparency*. 2012.
- Li, F., Hadjieleftheriou, M., Kollios, G., Reyzin, L. *Dynamic
  Authenticated Index Structures for Outsourced Databases*. SIGMOD 2006.
- Morrison, D. *PATRICIA: Practical Algorithm To Retrieve Information
  Coded in Alphanumeric*. Journal of the ACM 15(4), 1968.
- RFC 9162, *Certificate Transparency Version 2.0*.
- Prolly trees: the Dolt storage engine documentation.

Code read for *Storage: what working code does*, with the commit read.
Paths and line numbers in that section are from a reading of these
commits made for this design:

- Jellyfish Merkle Tree, `penumbra-zone/jmt` at 9b363c6 (Apache-2.0).
- IAVL, `cosmos/iavl` at 6e67cae (Apache-2.0).
- merk, `nomic-io/merk` at 898cc4e (Apache-2.0).
- go-ethereum, `ethereum/go-ethereum`, `trie` and `triedb/pathdb`, at its
  tip on 2026-12-01 (LGPL-3.0). Read for technique; no code is taken.
- Dolt, `dolthub/dolt`, `go/store/prolly`, at its tip on 2026-12-01.
