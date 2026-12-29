# Index · Ordered candidate buckets and joins

Import [`BelayRelational.Index`](../BelayRelational/Index.lean) for definitions
and [`BelayRelational.Index.Laws`](../BelayRelational/Index/Laws.lean) for proofs.

## One invariant

For key function k, source enumeration ys and table m,

```lean
Valid k m ys := ∀ c, probe m c = Keys.members k ys c
```

This specifies the sequence inside each bucket. It says nothing about
iteration order across buckets. A missing label has the empty sequence.
Repeated occurrences keep their relative order. No comparison, hashing
or default value is required on payloads. The reference `Table K B`
uses Lean `Std.HashMap K (List B)` with decidable equality and hashing
on K. The observable contract is lookup equality. Clients relying on
map internals would need separate proofs for a representation change.

`push` prepends one row to its bucket. `Valid.push` changes the source
from ys to y :: ys. `build` folds from the right, and `valid_build`
proves the invariant for all lists. A forward stream of pushes would
reverse each bucket. A physical hash collision still uses key equality.
A logical key intentionally shared by different values requires a recheck.

## Matching policy

`probe m c` retrieves candidates. `lookup m c keep` filters that bucket.
For a valid table, `Valid.lookup_iff` gives the precise local obligation

```lean
lookup m c keep = ys.filter keep ↔ ∀ b ∈ ys, keep b → k b = c
```

For a binary predicate p, prove [Keys.Covers](Keys.md) once when possible.
Every true match must have equal left and right labels. False positives
are safe only with the original residual predicate. The library treats p
as a total Boolean function. A client with observable failures or reads
must justify any skipped evaluations separately.

For example, mapping both a missing value and zero to label 0 can serve
strict or null-safe comparisons. In [some 0, none, some 0], label 0 has
three rows. Strict equality against zero returns two, strict comparison
against a missing value returns none, and null-safe comparison against
a missing value returns one. Dialects supply the predicates.

## What must be preserved?

| Observation | Executable operation | Sufficient evidence |
|---|---|---|
| Positive witness | `List.any` | A genuine matching candidate |
| Absence | `List.any` | No candidate matches and every source match would be included |
| Class size | Bucket length | Projected bag weight by `Valid.size` |
| Match count | `List.countP` | Matching multiplicity, including duplicates |
| First match | `List.find?` | Earliest matching occurrence or proven absence |
| Ordered expansion | `lookup` and `join` | Exact matching sequence per probe |

`hit`, `miss` and `existence` accept arbitrary candidate lists, including
reordered or repeated witnesses. They need no hash table. `Valid.any`,
`Valid.count` and `Valid.first` give stronger ready-made proofs from
the ordered table and local coverage. Count and first need no filtered
list allocation. A count alone loses the first payload. An unrechecked
class size can overestimate the matching count.

`sufficient` specializes Foundations `Summary.Enough` to any bucket
observation. Preserving the function of permitted single probes is
equivalent to preserving results for every finite list of such probes
on one fixed input. This assumes independent read-only probes, with no
edits between them.

## Composition

The exact equations for `Valid.join`, `Valid.anti` and `joinFamily_eq`
require a valid table for the right input and coverage of the predicate.
Every match must have equal left and right lookup keys. A valid index
alone can miss a cross-key match.

* `join m left p xs` returns the exact left-major flatMap of matching
  pairs. `joinRule` packages this as an [Observation](Observation.md)
  decoder from one built table. Reuse the same table across left inputs.
* `anti` retains left occurrences with no blocker in a closed right input.
  The caller defines what blocks a row. A future insertion or a new
  world can invalidate a previously established absence.
  For scalar WHERE NOT IN, a global NULL can block every left key. Prepare
  emptiness and a global blocker flag once, then use an exact probe only
  where necessary. See [retention checks](Verification.md).
  Projecting a truth value requires distinguishing false and unknown.
* For identity-sensitive work build over the source occurrences with
  `key ∘ Occurrence.value`. `fiber_eq` recovers the [Keys](Keys.md)
  family. `joinFamily_eq` proves equality to [Finite](Finite.md) expansion
  including both IDs. Build on a realized [Order](Order.md) view to
  retain that order. A table for a different permutation may change first.
* With uncertain keys, build after resolution or index a stable
  partition and recheck in the current world. The client uses
  [Demand](Demand.md) to share a bit across both inputs and
  `Observation.transfer` to prove outcome equality for every policy.
  Reusing a table built with the previous bit misses a match in the
  checked counterexample. A stable partition also needs stable membership
  or guards that correctly handle both missing and duplicate alternatives.

## Candidate counts

The client probes 64 left keys against 4,096 right occurrences distributed
evenly over those keys. Exact labels, eight residue classes and a constant
label produce 4,096, 32,768 and 262,144 candidate pairs respectively.
All return 4,096 matches. These are summed bucket lengths for full joins.
They exclude build costs, hashing, probes and allocation. No timing
speedup follows. A skewed bucket can require a full scan for each left row.
