# Belay Relational

A Lean library for working with finite data when duplicates, order and
shared decisions matter. The only package dependency is Belay Foundations.

## Keep the two sevens

Suppose sales arrive in the order `7, 2, 7, 4`. Keep amounts of at least
five and show the second sale that survived. Equal amounts belong to
different sales, so we keep a local identifier for each occurrence.

```lean
import BelayRelational.Finite.Laws
import BelayRelational.Order.Page

open Belay.Relational

def sales := Family.ofList [7, 2, 7, 4]
def qualifying := sales.select (fun amount => decide (5 ≤ amount))

#guard qualifying.rows == [7, 7]
#guard qualifying.domain.ids == [0, 2]
#guard (Order.cut qualifying.occurrences 1 1).map (·.key) == [2]

example (r : Family Nat Nat) :
    (r.project (fun amount => amount * 100)).domain.ids = r.domain.ids :=
  Family.ids_project r _
```

`ofList` numbers the input from zero. Filtering keeps the original IDs.
`cut` drops one occurrence and takes one in the given enumeration. The
example at the end proves that converting amounts to cents keeps the
IDs in order for **every** family of natural amounts with natural IDs.

To run the example, use `lake build --wfail` in this package, then
paste the block into `lake env lean --stdin` and send end of input.

## Pick an import

`import BelayRelational` brings in Finite and Order. For other modules,
import `BelayRelational.Keys`, for example. Append `.Laws` for the proof
interface. The declarations live under `Belay.Relational`.

| When you need to… | Read |
|---|---|
| Preserve identity through projection, filtering or joins | [Finite](spec/Finite.md) |
| Count every contributor but display a single real row per group | [Keys](spec/Keys.md) |
| Describe ties, pins and pages of a legal order | [Order](spec/Order.md) |
| Consult one shared decision across several reads | [Demand](spec/Demand.md) |
| Prove a cheaper reader answers the same question | [Observation](spec/Observation.md) |
| Narrow candidate rows without losing matches or changing order | [Index](spec/Index.md) |
| Update rolling totals and counts with a proof for every position | [Aggregate](spec/Aggregate.md) |

A family describes data in a single world. If the two sevens tie under
the requested order, the caller chooses which layouts are allowed.
When two reads must agree, use the same layout for both. The caller also
supplies domain policies such as missing values and comparisons.

See the [v1.1 contract](spec/Implementation.md) for boundaries, the
[verification contract](spec/Verification.md) for checks, and the
[SQLite comparison](spec/SQLite.md) for downstream examples. Run
`just test-relational` from the repository root for deterministic checks.
