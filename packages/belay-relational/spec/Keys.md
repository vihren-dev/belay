# Keys · Classification, grouping and representative selection

Import [`BelayRelational.Keys`](../BelayRelational/Keys.lean) for definitions
and [`BelayRelational.Keys.Laws`](../BelayRelational/Keys/Laws.lean) for proofs.

## What does a key determine?

Suppose the input contains three active occurrences.

| Source ID | Spelling | Score | Class |
|---|---|---:|---|
| 1 | A | 7 | a |
| 2 | a | 9 | a |
| 3 | a | 9 | a |

There is one class, three contributors and two possible displayed pairs
if every member is eligible. A projection of the chosen row can show
(A, 7) or (a, 9). It cannot show (A, 9). If only the first row survived
filtering, the class label would still be a, yet displaying a would
invent a spelling. The external client checks these distinctions
using a two-spelling example and proves the exclusion for every section.

## Classification

Use a function `k : A → K` directly. Its kernel `byKey k` is a Lean
`Setoid A`. Keep the equivalence explicit, since several comparisons may
apply to one row. To implement an independently specified equivalence
`s`, prove `Exact s k`, meaning `k a = k b ↔ s.r a b` for every pair.
`quotient_exact` supplies the mathematical model. With decidable label
equality, `same_fiber` permits replacing the quotient by any exact
classifier, even one with another label type. Compare groups at the
labels of a common row. Raw labels need not correspond outside the image.

A `Normalizer s` additionally returns a value of A in the original class
and is constant there. Exactness and idempotence follow. Use this extra
structure only when a canonical value matters. For an observation q,
`enough` equates Foundations `Summary.Enough k q` with class invariance.
Use Foundations `Summary.factor` for decoder existence on the image.
An executable decoder still needs a supplied implementation.

`Covers p left right` only requires matches to have equal labels. It
allows heterogeneous rows and false positives. `Covers.recheck` justifies
testing the original predicate inside a candidate bucket. A constant
bucket covers every predicate. It cannot implement general grouping.
SQL truth, null handling, coercion and collation belong to callers.
A match that rejects a null against itself cannot be a setoid.

## Finite partition

| Operation | Public result and guarantee |
|---|---|
| `labels k xs` | Foundations `Weighted.Domain K` with one ID per present label |
| `members k xs c` | Stable list filter, length equal to `ListModel.bag (xs.map k) c` |
| `fiber k r c` | Finite `Family I A` using `select`, empty for an absent label |
| `groups k r` | `Family K (Family I A)` using `tabulate`, lookup yields precisely the present fibers |
| `classify k` | Maps an `Active r` occurrence to a `Present k r` label |

Only executable classification by equality requires `DecidableEq K`.
Neither inputs nor source IDs require comparison. List users can work
directly with labels and members. Identity erasure commutes with fiber
selection. Each active occurrence belongs to exactly one class and keeps
its ID, including after restriction. Empty input yields zero groups.
Any global aggregate on empty input is a separate caller rule.

Within a fiber, source order is observable. Reordering the source preserves
label and member bags. Enumerate by first encounter. For example,
`[1,2,1]` gives `[1,2]` with the identity key. Appending input preserves
the old labels as a prefix, even when old classes acquire new members.
A client relying on a different outer sequence must supply an ordering
or prove permutation invariance. The reference scans per
label and can take quadratic time. It sets no performance target.

Use a section per shared decision, with a reader-to-slot map and eligibility
checks on picks. Different decisions can still be constrained together.
Use the finite table below to decode a section after the
input is known. Every section must have an encoding.

## Witnessed display

A `Section k r` supplies `pick : Present k r → Active r` and a proof
`classify k (pick c) = c`. Both ends refer to the same fixed input.
Use the constructor for arbitrary policies. `choose` accepts a bounded
position per fiber. `complete` proves that every section has such an
encoding, using classical choice only for existence. `first` explicitly
selects position zero. It depends on source enumeration.

`representatives s : Family K (Occurrence I A)` retains both identities.
`lookup_representatives` recovers the exact pick. Picking again through
its class returns the whole same occurrence. For a fixed section,
`Section.observe_iff` says replacing every active row by its pick
preserves q exactly when classification suffices for q on this input.
Two legal sections may disagree. A policy restricting picks to winners
or coupling different groups must prove its additional conditions.
Demand owns realization and sharing across observations.

## Finite decision tables

Use the [exact signatures](Signatures.md). Keys.position takes a list
of key and natural-number pairs followed by the queried key. It uses
the first matching entry or zero. Keys.chooseMod takes k, r, then codes.
It returns a Section on exactly r by reducing each entry modulo that
fiber's positive length. No class exists for an absent key. Codes need
no coverage proof and repeated entries never override an earlier one.
Keys.Laws provides choose_complete for any section, including empty input,
and labels_prefix for every appended suffix. The latter fixes encounter
order on append without constraining SQL output order.
