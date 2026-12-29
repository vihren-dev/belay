# Downstream comparison with the SQLite model

The external package in `tests/relational` imports both the public
Relational API and the real SQLite Lean model. Prove the equations below
there. Keep the production packages independent. The SQLite model, its
callers, the umbrella package, judge, oracle and corpus are unchanged.
The [differential checks](Verification.md) also use the pinned SQLite CLI.

## Bag erasure

For any family `r : Family I A` write `erase r = Bag.ofList r.rows`.
For `s : Family J A`, prove `erase r = erase s ↔ r.SameBag s`.
With decidable payload equality this is equivalent to agreement of
Foundations `ListModel.bag` counts at every payload. Allow distinct
ID types and repeated payloads.

Require the following equations for arbitrary sources and functions
of the indicated shape.

| Family operation | Observation after erasure |
|---|---|
| `r.project f` | Map `f` over `erase r` |
| `r.select p` | Filter `erase r` by `p` |
| `r.unionAll s` | Bag append of `erase r` and `erase s` |
| `r.bind f` | Bag flatMap of `fun a => erase (f a)` over `erase r` |
| `r.extend f` with child IDs depending on the parent ID | Bag flatMap of `fun o => erase (f o.key o.value)` over `Bag.ofList r.occurrences` |

The last equation retains the parent occurrence until expansion.
Erasing the parent ID early could make equal payloads indistinguishable
to a function that produces different children for each ID.

## DISTINCT

Let `k : A → K` have decidable equality on `K`. Compare two occurrences
by `same k x y = decide (k x.value = k y.value)`. For every bag `b` of
whole occurrences, require

```text
(Bag.ofList r.occurrences).distinct (same k) b ↔
  ∃ codes, b = Bag.ofList (Keys.representatives (Keys.chooseMod k r codes)).rows
```

Prove both that each section gives a valid pick and that any valid pick
comes from one section, up to permutation. Use the same section for all
fields. A key implementing an application equivalence needs evidence of
exact classification.

## Stable order and unresolved peers

For every total transitive Boolean comparator `le`, require equality
`stableSort le xs = xs.mergeSort le` of the full lists, including order
within ties. Antisymmetry is unnecessary. For any decidable ranking `q`,
set `cmp q x y = decide (q.le x.value y.value)`. Prove the occurrence
list of `Order.realize q r xs h` equals `stableSort (cmp q) xs` for
every seed permutation `h : xs.Perm r.occurrences`.

Let `blocks q r` be `Ranked.rankLists (cmp q) r.occurrences` mapped
through `Bag.ofList`. For every occurrence list `ys`, prove equivalence
of `Ranked.arrange (blocks q r) ys` with being a permutation of the input
occurrences whose payloads are sorted by `q`. No pins apply here.

For all natural offsets `d` and limits `n` prove

```text
(Ranked.window d (some n) (blocks q r) >>= Ranked.arrange) ys ↔
  ∃ t, t < Order.Peers.bound q r ∧
    ys = Order.slice (Order.Peers.arrange q r t).view.occurrences d (d+n)
```

Test repeated values, cuts inside ties and zero limits. This characterizes
one observed page. A client reading multiple pages of a shared layout must
witness them with the same arrangement. Picking separate codes for each
page can duplicate a row or omit one.
