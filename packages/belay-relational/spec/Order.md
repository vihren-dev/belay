# Order · Legal layouts, ties and pages

Import [`BelayRelational.Order`](../BelayRelational/Order.lean) for definitions
and [`BelayRelational.Order.Laws`](../BelayRelational/Order/Laws.lean) for proofs.
Partition restriction lives in [`Order.Partition`](../BelayRelational/Order/Partition.lean).

## What must an execution provide?

Consider three occurrences ordered by ascending score.

| ID | Score | Contribution |
|---:|---:|---:|
| 0 | 7 | 3 |
| 1 | 7 | 2 |
| 2 | 11 | 10 |

Both [0,1,2] and [1,0,2] satisfy that ranking. A pin of ID 0 at
position zero excludes the second. In either layout the score-7 block
occupies [0,2). Reading the first contribution gives 3 or 2. Summing
through the first peer block gives 5. Every observation of a single
realization uses the same permutation.

### Layouts and constraints

* `Layout r p pins` packages a [Finite](Finite.md) family view and a
  `ListModel.ValidOrder` proof covering permutation of whole occurrences
  and legality on active IDs. The permutation prevents reassigning payloads to IDs.
  Equal payloads may move independently. `layout` derives uniqueness and
  the ID permutation from the occurrence permutation.
* Use Foundations `Order.Strict`, `free`, `Pin` and `Pinned` directly.
  Positions are zero-based. Inconsistent constraints may admit no layout.
  `Layout.position` recovers an active ID at its index with decidable ID
  equality. `Layout.bag` uses Foundations `Order.values`.
* In `BelayRelational.Order.Partition`, `Layout.partition k c` restricts both source and view via
  [Keys](Keys.md) fibers. It preserves surviving precedence and drops
  positional pins because filtering changes coordinates. The original
  layout still witnesses the original pins. A partition may be empty.

### Comparisons and realizations

`Ranking A` is a total preorder, with explicit transitivity and totality.
`onKey` lifts it through any projection. `peers` is its symmetric part as
a Lean setoid. Incomparability under a general partial order can fail
transitivity, so arbitrary ID precedence cannot define peers.
For decidable comparison, `Ranking.strict` gives Foundations strict order
and `respects` equates its precedence condition with pairwise sortedness.

For ranking q and source r, require both a legal layout o and
`Sorted q o.view.rows`. A physical comparison can refine q if the output
still satisfies that condition. Keep q for semantic peers. An explicit
extra semantic ordering term may itself change q and split ties.

`realize q r seed h` sorts a permutation of the original occurrences by
payload, with free ID precedence and no pins. `realize_sorted` proves
soundness. `realize_fixed` proves coverage when every seed permutation
is available, since a sorted seed reproduces itself. One fixed seed gives
one witness. Required pins, shared choices, plan restrictions and
reachability in an actual engine require their own evidence. V1 includes
no general constrained permutation generator.

### Peer blocks and positions

For pivot a in a list xs, `before q xs a` counts strict predecessors,
and `through q xs a` counts rows preceding or tied with a. Both counts
are permutation invariant. A present row's one-based rank is before + 1.
Its physical position may vary. Dense rank counts distinct predecessor
classes, a separate observation available via Keys labels.

For sorted xs and `Keys.Exact q.peers k`, the central equation is

```lean
slice xs (before q xs a) (through q xs a) = Keys.members k xs (k a)
```

`peer_interval` proves the same equation on families with IDs preserved.
An absent peer class has zero width. For a decidable total preorder,
`Ranking.peer_convex` explains why peers form one block.
An unrelated grouping key can occur in multiple disjoint runs.

### Slices and demand

`slice xs lo hi` uses half-open bounds, clipped to the input. Crossed
bounds give an empty result. `interval` lifts this operation to families.
The laws cover size, address translation, prefix splitting, projection
and erasure to lists. `page` equates the slice from d to d+n with
dropping d and taking n. These are pure list equations.

`page_blocks` permits filtering just the first d+n rows before dropping d
when all accepted rows precede all rejected rows. A leading rejected
null followed by a present value defeats the shortcut at limit one.
Neither law justifies skipping effects, sort work or errors. Dialects
resolve NULL placement, conversions, negative bounds and frame rules.

The [Page leaf](../BelayRelational/Order/Page.lean) exposes `cut xs d n`, returning
the clipped bounded page, and `cut_eq`, equality to drop followed by take.
It returns immediately at zero and consumes no decisions. A caller owns the unlimited case.

Use `windowPage` with `slice_filter_blocks` for the same
accepted-prefix case. Return immediately at zero limit. Otherwise drop d,
take n, then filter the window. See [workload checks](Verification.md).
For arbitrary ties use the bounded peer decoder below.
Prove exact coverage for unconstrained permutations within peer blocks.
Additional pins need separate evidence.

### Bounded peer permutations

The [signature list](Signatures.md) fixes all binders and defining
modules. In Order, Peers.base uses stable realization on the input
enumeration. Peers.bound counts the codes needed for this base using
Peers.ways on occurrences. The empty input needs one code. Peers.mix
decodes a position per insertion. Its perm theorem is needed to construct
Peers.arrange q r n, a Layout of r with free precedence and no pins.
Its view feeds partition directly. For every natural n, the view is
a sorted permutation. Only the coverage direction needs a bounded code.
No additional positional constraints are inferred from the layout type.

Order.Laws exports Peers.sorted, complete, arrange_view, legal and
arrange_iff. The last theorem characterizes the bounded image by whole
occurrence permutation and sorted payloads. Order.Laws also exposes structural,
structural_eq and realize_compute for reducing small concrete proof goals.
Execution retains merge sort. No search policy or uniform distribution
is implied. A single block of `m` tied occurrences has `m!` possible
permutations, even if every payload is equal. The finite bound supports
coverage proofs without requiring clients to enumerate the whole space.

### Two candidates

`rankTwo q x y : Deferred Bool Bool` returns true for right-first.
It is known for a strict comparison and pending on the identity bit for
a tie. `rankTwo_iff` characterizes both possible orientations exactly.
`rankTwo_sensitive` equates sensitivity to that bit with peerhood.
This is the unrestricted pair case. An extra pin can resolve a tie.
Demand owns assignment, realization and correlation. Independent pair
bits for three or more rows can form cycles.
