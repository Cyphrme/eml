# MODEL: Keyed Merkle Tree

<!--
  Design model for a keyed mutable Merkle tree: an ordered map from byte
  keys to payloads whose shape is a function of its key set alone, whose
  root for a small set is the plain canonical Merkle root over the sorted
  entries, and which carries one digest tree per hash algorithm over one
  shape. It replaces the positional mutable tree (`cmt`). This document is
  a design for review; no code exists for it yet.
-->

**Status.** Proposed, revised once after review. Nothing here is
implemented. The section *Open for the maintainer* lists what is not
decided; the first item there, what a proof from this tree may claim,
blocks the proof part of the design and nothing else.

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

The tree gives a root and lookup by key. It does **not**, as designed
here, give a short proof that an entry is in it: with the hashing left as
it is, such a proof is unsound. That is the first open item.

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
The hashed b-trie with flat bucket roots is new in this document, and the
place where its newness matters is the open item on proofs.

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
- A differential against `cmt` while both exist: same entries in key
  order, same hasher, same root, for sizes 1 to 256.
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

This is a statement about placement. It is not a statement about what a
proof establishes; see the first open item.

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

This is `cmt`'s bulk registration, plus the removal `cmt` lacks. A leaf
whose payload has no value for a family is still expressible: the
application's `Hasher` returns the null constant for it, as it does today.
What is not carried over is `add_algorithm_at`, which registers a family
for one cell only. Whether that is needed is the third open item.

*Evaluator.* A property test: after any sequence of family additions and
removals, each registered family's root equals the reference, and an
instrumented hasher for a removed family is never called again.

#### 8. Discarding a change

*Property.* A tree value can be copied in constant time, and a change to
one copy leaves the other untouched.

The consumer applies a batch of changes that may be refused as a whole. It
needs the pre-batch tree intact until the batch is accepted. Nodes are
immutable and shared; a change builds new nodes for the changed bucket and
its ancestors and shares the rest. This is path copying, which Driscoll,
Sarnak, Sleator and Tarjan (1989) describe as the existing method, due
independently to Myers and others, that their own techniques improve on.
Dropping a copy discards its changes.

*Evaluators.* Isolation: take a copy, apply any changes to it, and the
original's roots and membership are unchanged. Sharing: after a one-entry
change, every node off the changed path is the same allocation in both
copies, and the number of new nodes is at most the path length plus the
children of one split. A deep copy passes the first test and fails the
second.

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
| Copy | 0 | 0 |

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
  costs at most one bucket.

### Implementation control and size

Every mutation recomputes the node for the touched prefix from the
definition (`G(p)` and the bucket rule). Split and merge are not separate
code paths; they are what the definition gives on either side of `b`.
That sentence is the maintainability control: case analysis of split
against merge is where this structure would grow.

Expected source size, excluding tests: about 1,100 lines (nodes and the
persistent update, 350; per-family digests and the fold, 200; family
registration and removal, 100; lookup, iteration and errors, 200; the
remainder documentation). That is an estimate made before any code. The
stop line for this work is `cmt`'s 1,413 lines plus half, about 2,100.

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

### Open for the maintainer

#### 1. What a proof from this tree may claim (blocking for proofs)

The first draft said a membership proof was sound because the verifier
computes the leaf digest from the entry. That is wrong, and four reviews
showed it independently.

- With an unprefixed hasher, `leaf(c1‖c2) = node(c1, c2)`. An interior
  node has a leaf preimage: its children's digests concatenated. In a
  one-bucket tree of five entries, the payload made of the five leaf
  digests verifies with an empty proof.
- With a hasher whose leaf is the payload's own bytes, as the motivating
  consumer's is, an entry whose value its owner chose can be read as a
  node. One planted value `H(t1‖t2‖t3)` makes `t1`, `t2` and `t3` each
  verify as members, though none is an entry.
- No key is hashed and a path carries no key bytes, so a proof cannot
  show that a payload is *at* a key.
- A path carries no depth and no node type, so the verifier cannot tell a
  bucket from an interior node.

None of this needs a collision or a preimage. The root, lookup and every
property above are unaffected. What is open is the proof contract. The
options the reviews named:

| Option | What changes | Roots of at most 256 entries | What it gives | What it costs |
| :-- | :-- | :-- | :-- | :-- |
| **(a) Label interior-node hashes** (a type byte and the branching byte in the hash input of interior nodes only) | Hashing above 256 entries | Unchanged: interior nodes exist only above 256 | Above 256, each step's type and key byte are checkable, so a path is tied to a key prefix | A tag in a hash input, which the consumer's standing rule forbids and the Spine's unprefixed hashers avoid. A tree that is one bucket, which is every tree of at most 256 entries, is still untagged, so the five-digest forgery above remains |
| **(b) Full opening** (the verifier is given a node's whole child list, takes the member as a typed value whose leaf digest it computes, and folds every level itself with the tree's own rule) | The proof contract; no hashing | Unchanged at every size | Sound for members the application can type, such as a key or a signed message. No shape is taken from the prover | Proof size is the whole bucket (the same 255 digests a path would carry). Above 256 entries a sub-bucket is again an unopened digest, so soundness needs every entry disclosed, linear in `n`, or (a) as well |
| **(c) Commit keys into hashes** (the leaf digest covers the key, as Jellyfish Merkle Tree's does) | Every leaf | **Changed**, unless the key is itself the leaf digest | Key-to-value binding; with (a), absence proofs | Every root the consumer has, its identifiers, and its whole corpus |
| **(d) No proof from the tree** (the crate offers roots and lookup; a consumer that must convince a third party discloses entries and the third party rebuilds the root with the crate) | The API | Unchanged | Nothing to get wrong in the crate | The same disclosure as (b), stated as the consumer's job |

(b) is the form the motivating consumer has already decided for its own
verifiers. (a) and (b) combine. This document does not choose.

#### 2. The data tree

*Its shape.* The consumer's specification says "DR is sorted by `now` and
secondarily `czd`"; "Data Tree (DT) is a binary Merkle Tree that stores
user actions"; and "Principal may construct DT in append only mode. Nodes
may represent ... Sorted Merkle Maps, Merkle Patricia Tries ... Sparse
Merkle Trees". Its code hashes all actions as one flat list. Proposed, and
unopposed in review: the data tree is this tree, keyed as above. The
alternatives are a binary shape (root changes from three actions up, and a
second tree type) or keeping the flat hash (no incremental update).

*Where it lives.* Two positions from review:

- Hold it in memory with the principal's other trees, rebuilt on load. One
  tree type, no special case. But the data tree grows with every action
  ever recorded, each load costs `O(actions)`, and that much stays in
  memory, against the maintainer's rule that state held in memory must be
  a bounded, rebuildable cache.
- Do not hold it. A verifier never needs it: the consumer sets the data
  root to the value a signer signed and does not recompute it. Only a
  signer needs the root, so build the tree from stored actions when a
  signer asks, and drop it. That costs `O(actions)` per signed data root
  and holds nothing. A live data tree would wait for a storage-backed
  tree, which is outside this work.

The key, auth, state and principal trees are bounded by keys and nonces;
no review objected to holding those in memory.

#### 3. Per-node null digests per family

The consumer's specification says of multi-algorithm trees: "A particular
node is only populated in trees where the digest is calculated; in variant
trees where a node value is not calculated the value remains null." `cmt`
models that with `add_algorithm_at`, which gives one cell a digest under a
family and leaves the rest null. This design keeps null leaves through the
`Hasher` (a payload with no value for a family yields the null constant)
and drops registering a family for a single entry. No current caller uses
it. Whether the specification's sentence requires more than the `Hasher`
gives is the question.

#### 4. Smaller choices

- The crate's name. Proposed: `canonical-kt`, library name `ckt`. Both
  names were free on crates.io when checked. The pairing with
  `canonical-mt` ends when `cmt` is deleted.
- Equal entries: the rule above.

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
- Driscoll, J., Sarnak, N., Sleator, D., Tarjan, R. *Making Data
  Structures Persistent*. Journal of Computer and System Sciences 38(1),
  1989. For persistence in general; it credits path copying to Myers and
  others.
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
- Jellyfish Merkle Tree: the `jmt` crate's node types.
- Prolly trees: the Dolt storage engine documentation.
