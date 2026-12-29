# Aggregate · Conservation and rolling aggregation

Import [`BelayRelational.Aggregate`](../BelayRelational/Aggregate.lean) for definitions
and [`BelayRelational.Aggregate.Laws`](../BelayRelational/Aggregate/Laws.lean) for proofs.

## Ordered contraction

Use Foundations `Combine W` directly. Its unit, associative combination
and two identity laws let callers compute adjacent blocks separately.
`merge_iff` characterizes a mergeable summary. It sends the empty list to
the unit and concatenation to combination exactly when it is the ordered
fold of its singleton summaries. Reordering requires additional evidence,
such as commutativity for `Combine.perm`. Use `Combine.ofWeighted` and
`Combine.agrees` for weighted inputs. Plain order-sensitive folds remain
available via Lean lists.

`contract` replaces each child expansion in `Family.extend` with a local
contribution. The equality obligation applies only to active parent
occurrences. The child ID type may depend on the parent ID. `conserve`
gives the payload-only form for `Family.bind`. Both reuse `Combine.nested`.
These rules permit avoiding materialization when the local contribution
is cheaper. They make no cost claim for an arbitrary implementation.

For example, to sum a value repeated once per matching child, a local
contribution can be the value times the matching multiplicity, if the
arithmetic admits that equation. Repeated parent occurrences still
contribute separately. Checked overflow or observable errors may invalidate
a replacement that changes evaluation order.

## Exact rolling state

| API | Meaning |
|---|---|
| `Acc` | `Int × Nat` holding exact total and number of contributors |
| `combine` | Componentwise addition with unit (0,0) |
| `summarize xs` | Sum and length of `xs.filterMap id` |
| `enter s x` | Append one optional contribution |
| `leave s x` | Remove the actual outgoing head from a valid summary |
| `frame pre xs n` | Last pre+1 rows of the first n rows, for n within the input |
| `reference pre xs` | Recompute the complete sequence independently by slicing |
| `rolling pre xs` | Array of raw states in input order |
| `rollingWith emit pre xs` | Apply a pure finalizer at each output push |

A missing contribution occupies a row position. Its numeric contribution
and contributor count are both zero. `summarize_total`, `summarize_append`
and `summarize_perm` relate the state to the ordered fold, adjacent blocks
and whole-frame permutations. The state alone cannot recover the outgoing
head. Subtracting a value from a frame that never contained it can corrupt
the total. Keep the original array available.

The input is one already ordered partition. A nonnegative pre counts
preceding rows, with the current row always included. Width one uses zero.
For index i, the direct frame is the half-open interval [i − pre, i + 1)
using natural subtraction. Widths exceeding the input give running prefixes.
Empty input produces an empty array.

Preallocate output capacity for all rows. For identity-sensitive use, pair
each result with the original occurrence at its index before changing order.
The [checked-scan comparison](Verification.md) requires all frame prefixes
to fit. The loop stays exact even on eviction. A bounded loop needs additional
transition proofs. A finalizer cannot recover overflow or make NaN invertible.

## Complete loop theorem

For every input, pre, result type B and pure function emit from Acc to B,

```lean
(rollingWith emit pre xs).toList = (reference pre xs.toList).map emit
```

The proof reduces the executable range loop to a fold using Lean's
range and list equations. After n iterations the state equals the direct
summary of `frame pre xs.toList n` and the output contains precisely the
first n finalized reference states. Initially both are empty of contributions.
At iteration i the incoming index is in bounds. When i exceeds pre,
`frame_head` identifies the outgoing element at i − pre − 1 and proves
that access is in bounds. Otherwise the frame grows. `frame_succ` puts
the incoming element at the end. `transition` uses `slide` or `appendOne`
as appropriate. Induction extends the output by exactly one element.
Instantiating n at array size proves `rollingWith_correct`.

`rolling_correct` specializes to raw states. `rolling_at` identifies
every valid position. `rollingWith_size` rules out extra or missing
outputs. `emit_fusion` proves equality to a separate array map, including
an empty partition.

For n rows the loop performs n incoming array reads and
max(0, n − (pre + 1)) outgoing reads. It stores one current state and
the output array. Exact integer operations and arbitrary finalizers may
have nonconstant costs. The algorithm avoids a separate presentation
pass. No new wall-clock speedup is claimed.

## Application boundary and checks

The [window client](Verification.md) emits a missing sum only when
the contributor count is zero. It proves the full nullable result for
both presentations against direct frame evaluation. It also checks
[Keys](Keys.md) partitioning through [Index](Index.md) on an Order layout,
and transfers the loop through [Demand](Demand.md) and
[Observation](Observation.md) under arbitrary admissibility predicates.
SQL finalization, sorting, frame selection, conversion, failure ordering
and bounded arithmetic remain application obligations. A different
inverse, peer frame, exclusion or floating accumulator needs its own law.
