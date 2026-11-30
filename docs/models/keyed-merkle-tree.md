# MODEL: Keyed Merkle Tree

<!--
  Design model for a keyed mutable Merkle tree: an ordered map from byte
  keys to payloads whose shape is a function of its key set alone, whose
  root for a small set is the plain canonical Merkle root over the sorted
  entries, and which carries one digest tree per hash algorithm over one
  shape. It replaces the positional mutable tree (`cmt`). This document is
  a design for review; no code exists for it yet.
-->

**Status.** Proposed. Nothing here is implemented. Sections marked
*Decision for the maintainer* are choices this document proposes and does
not make.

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
  otherwise the children are concatenated and hashed. No tag, prefix or
  count enters any hash input.
- The `Hasher` seam. The application decides what a leaf digest is under
  each algorithm.
- One copy of the data and one digest tree per algorithm beside it.
- The append-only log, its seals, snapshots and proofs. None of it is
  touched.

### What is given up

- **Sealing a mutable tree into a log.** `cmt` can be frozen into the
  frontier of an append-only log without the data and with the same root,
  because the two share a positional shape. A keyed tree cannot. Its
  entries can be appended to a new log in key order by a party that holds
  them, and the log has a new root. The maintainer has accepted this.
- **Non-membership proofs.** See property 9.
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

The burst trie (Heinz, Zobel, Williams 2002) is the same idea as a string
index: a container is split into a trie node and child containers when it
grows too large. It splits and never merges, so its shape depends on
history. The rule here is the b-trie's: a prefix is a bucket exactly when
at most `b` keys lie under it, in both directions.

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

- An **entry** is a pair `(key, payload)`. Keys are byte strings, unique
  within a tree. Payloads are opaque bytes.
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

### The nine properties

Each property is stated with the evaluator that checks it. The evaluators
are the tests the implementation is written against, before the code.

#### 1. Root compatibility

*Property.* For every tree of at most `b` entries and every family, the
root equals `nary_mr` over the entries' leaf digests in key order.

This holds by the definition above: such a tree is one bucket. It is the
canonical root algorithm of the consumer this work is for: "Collect
component digests ... Empty components are omitted", "Sort
lexicographically (byte comparison)", "Promote without hashing if only one
digest component exists", "Collapse if all children are of equal value",
then hash. It is also byte for byte what `cmt` produces at arity 256 for up
to 256 cells, and at arity 2 for two.

*Evaluators.*

- A property test: for random entry sets of size 1 to `b` and one to three
  families, the root equals `nary_mr` over the sorted leaf digests.
- A differential against `cmt` while both exist: same entries in key
  order, same hasher, same root, for sizes 1 to 256.
- In the consumer: its golden corpus regenerates with no changed vector.

*What changes.* A tree of more than 256 entries has a root different from
the positional tree's. The consumer has no such tree in its corpus.

This property is the only one that could stop the design. It does not.

#### 2. One shape for every family

*Property.* The shape is a function of the keys alone. It does not depend
on any family's digests, on which families are registered, or on the order
in which they were registered.

It holds because the shape reads key bytes and counts entries, nothing
else. Shapes that place a key by a hash of it need to choose a hash; this
one needs none. Keys that are themselves digests are already uniform. Keys
that are not, such as a timestamp followed by a digest, share long
prefixes; property 3 keeps those free.

*Evaluator.* A property test: for any entry set and any sequence of family
additions and removals, the node structure is identical, and each family's
root equals the root of a tree built with that family alone.

#### 3. Promotion and collapse

*Property.* An interior node with a single child has that child's digest.
A node whose children are all equal has that value. Both follow from
`nary_mr` and add nothing to it.

Promotion is what makes shared prefixes cost nothing. When every entry
under `p` shares its next byte, `p` has one child and no hash is computed
for it. A thousand keys that begin with the same seven bytes produce no
node for those seven bytes.

*Evaluator.* A property test: prepending the same bytes to every key of a
tree leaves every family's root unchanged.

#### 4. Stable coordinates

*Property.* An entry's coordinate is its key. The path from the root to
an entry is the sequence of key bytes at which branching occurs, ending in
its bucket. A change to another entry alters that path only if it moves a
prefix of this key across the bucket capacity.

This replaces the positional `(index, tree_size, arity)` coordinate for
mutable state. Like that coordinate, it does not depend on the hash or on
canonicalization, and the structural path is derived from it, never
stored.

*Evaluator.* A property test: after inserting or removing a key that
shares no branching node with `k`, the sibling digests on `k`'s path are
unchanged except at the root level, and `k`'s proof still verifies against
the new root once the changed sibling is replaced.

#### 5. One root per key set

*Property.* Two trees holding the same entries under the same families
have the same roots, whatever sequence of operations produced them.

*Evaluator.* A metamorphic test: apply one set of insertions and removals
in many random orders, with removals of keys that were added and removed
again in between, and compare roots and node structure. A model-based
test: after any sequence of operations the tree agrees with a plain sorted
map on membership, and its root equals a from-scratch build of that map.

#### 6. Keys

*Property.* Keys are unique. The tree stores what the application gives it
and never derives a key.

For a membership proof to mean "this entry", the verifier must be able to
compute the leaf digest from what it is checking. That is the
application's part: a member is presented as its preimage, never as a
digest (property 9).

How the motivating consumer would key its components is its own decision.
It is shown here because it is what property 1 has to serve:

| Component | Entries | Key |
| :-- | :-- | :-- |
| Key tree | key thumbprints and nonces, sorted together | the digest bytes |
| Auth, state and principal trees | a few named children in a fixed order, then nonces sorted | one byte for the role (`0x00`, `0x01`), then `0x02` followed by the nonce |
| Data tree | signed actions, "sorted by `now` and secondarily `czd`" | `now` as eight big-endian bytes, then the action digest |

In each case key order is the order the consumer's rule already states, so
its roots are unchanged while a component has at most 256 entries.

*Decision for the maintainer: equal entries.* A flat list can hold the
same digest twice; a map cannot hold one key twice. The only known case is
a nonce chosen equal to an existing thumbprint. Either the application
refuses the second as a duplicate, or it gives the two entries distinct
keys. The first is simpler and changes the root for that one case from
`H(t‖t‖x)` to `H(t‖x)`.

*Evaluator.* Inserting an existing key is an error, not an overwrite;
`set` on an existing key is the overwrite.

#### 7. Families

*Property.* A family is registered or it is not. Registering one computes
its digests for every existing node. Removing one discards them. A removed
family has no root and costs nothing on later changes. There is no
timeline: a mutable tree has no notion of a position at which an algorithm
started.

This is `cmt`'s bulk registration, plus the removal `cmt` lacks. The
per-cell retroactive add (`add_algorithm_at`) is not carried over: its
purpose is a tree in which some cells have a digest under an algorithm and
others are null, and no consumer uses it.

*Evaluator.* A property test: after any sequence of family additions and
removals, each registered family's root equals that of a tree built with
it from scratch, and an instrumented hasher for a removed family is never
called again.

#### 8. Discarding a change

*Property.* A tree value can be copied in constant time, and a change to
one copy leaves the other untouched.

The consumer applies a batch of changes that may be refused as a whole. It
needs the pre-batch tree intact until the batch is accepted. Nodes are
immutable and shared; a change builds new nodes for the changed bucket and
its ancestors and shares the rest. This is path copying, the standard way
to make a tree persistent (Driscoll, Sarnak, Sleator, Tarjan 1989), and
what versioned Merkle tries do. Dropping a copy discards its changes.

*Evaluator.* A property test: take a copy, apply any changes to it, and
the original's roots and membership are unchanged; the copy's roots equal
a from-scratch build.

#### 9. Proofs

*Membership.* A proof for an entry under one family is a list of steps
from its bucket to the root. Each step carries the other children of one
node, in order, and the position of the running digest among them: the
shape `spine::ProofStep` already has. The verifier:

1. computes the leaf digest from the entry's payload with its own hasher;
2. folds each step with `nary_mr`;
3. accepts if the result equals the trusted root.

It refuses a step with no siblings and a step whose siblings all equal the
running digest. Neither changes the digest, so allowing them would let one
entry have many proofs. The first refusal is the Spine's existing rule for
promoted steps; the second is its twin for collapse.

What an accepted proof shows: the entry's leaf digest occurs under the
root, at the position the steps give within each node. It shows this
*because the verifier computed the leaf digest from the entry*. No hash
input says whether a digest is a leaf or a node, so a verifier handed a
bare digest could be shown an inner node. That is a property of the hash
construction, which this design does not change, and it is why the member
is always a preimage.

The verifier lives in the new crate and uses `nary_mr`, `Hasher` and
`ProofStep` from the Spine as they are. The Spine is not edited.

*Non-membership is not provided.* To show a key is absent, a verifier
would have to know that the node it is shown is the bucket for that key's
prefix and not an interior node. Without tags in hash inputs the two are
indistinguishable from digests alone: a bucket of 256 entries and a node
of 256 children are both a hash over 256 digests. `cmt`'s non-membership
proof (inclusion of the null constant at a position) does not carry over,
because a keyed tree has no null positions. No consumer uses one.

*Evaluators.* For every entry of random trees, the proof verifies. Any
single change to a proof (a sibling altered, added or dropped; a position
changed; a zero-sibling or all-equal step inserted) is refused. A proof
for an entry does not verify with a different payload.

### Costs

`n` entries, `L` branching nodes on the path to a key, digests of width
`w`. For keys that are uniform digests, `L` is about `log256(n / b)`.

| Operation | Hash calls per family | Digests hashed per family |
| :-- | :-- | :-- |
| Change one entry | `L + 1` | at most `b + 257·L` |
| Change that splits or merges a bucket | at most `258 + L` | at most `2b + 257·L` |
| Root | 0 (read) | 0 |
| Register a family | one per node | `n` plus one per child |
| Remove a family | 0 | 0 |
| Copy | 0 | 0 |
| Membership proof size | | at most `(b − 1) + 256·L` digests |

For `n <= 256` a change is one hash over `n` digests, as today. A model of
the shape, with uniform 32-byte keys, gave these averages per change: 170
digests at 257 entries, 274 at 4,096, 460 at 65,536, with two branching
levels at the last size. With timestamp-then-digest keys at 65,536 entries
it gave 341.

Proofs are wide, not deep. A member of a full bucket carries 255 sibling
digests, about 8 KB at 32 bytes each. That is the price of property 1: a
flat node cannot be opened with fewer siblings than it has.

The implementation carries these bounds as tests with a counting hasher,
at sizes up to at least 65,536. The positional tree's cost was documented
and never measured.

### Decisions for the maintainer

1. **The data tree.** The consumer's specification says three things:
   "DR is sorted by `now` and secondarily `czd`"; "Data Tree (DT) is a
   binary Merkle Tree that stores user actions"; and "Principal may
   construct DT in append only mode. Nodes may represent ... Sorted Merkle
   Maps, Merkle Patricia Tries ... Sparse Merkle Trees". Its code today
   hashes all actions as one flat list.
   - *Proposed:* the data tree is this tree, keyed by `now` then digest,
     like every other component. Its root is unchanged up to 256 actions
     and there is one tree type.
   - *Alternative:* a binary shape, to follow the middle sentence. It
     changes the root from three actions up and needs a second tree type.
   - *Alternative:* keep the flat hash. No incremental update is possible.
2. **Memory or storage.** *Proposed:* in memory, as a function of entries
   the application already persists, rebuilt when a principal is loaded.
   Node overhead is about one node per bucket. A tree larger than memory
   would need a storage trait and backends, which is outside this work.
3. **The crate's name.** *Proposed:* `canonical-kt`, library name `ckt`,
   beside `canonical-ml` and `canonical-mt`.
4. **Equal entries** (property 6).
5. **Key order.** No key order proposed here differs from the sort order
   the consumer's specification states.

### Out of scope

- Sealing, filling or converting a keyed tree to a log.
- A storage backend.
- Non-membership, range and consistency proofs.
- Any change to `spine`, `cml`, the log driver, or the storage crates.
- A binding root over families for the keyed tree, unless moving this
  repository's own users onto it shows one is used.

### What follows in this repository

- A new crate holds the tree, written against the evaluators above.
- `polydigest`'s mutable wrapper and `emt` move onto it. `seal` on a
  mutable tree, `FillKind::Emt`, `rebalanced_skeleton` and
  `rebalanced_bag` are removed with their tests and examples.
- `cmt` is deleted.

### References

- Auvolat, A. and Taïani, F. *Merkle Search Trees: Efficient State-Based
  CRDTs in Open Networks*. SRDS 2019.
- Crosby, S. and Wallach, D. *Efficient Data Structures for
  Tamper-Evident Logging*. USENIX Security 2009.
- Dahlberg, R., Pulls, T., Peeters, R. *Efficient Sparse Merkle Trees*.
  NordSec 2016.
- Driscoll, J., Sarnak, N., Sleator, D., Tarjan, R. *Making Data
  Structures Persistent*. Journal of Computer and System Sciences 38(1),
  1989.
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
