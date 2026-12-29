# Belay Relational v1.1 · Standalone implementation contract

The library gives applications a common way to specify a finite result,
execute it and prove that a cheaper computation preserves the required
observation. Its seven module contracts, [public signatures](Signatures.md),
[downstream equations](SQLite.md) and [acceptance suite](Verification.md)
form one specification. Preserve binder order, hypotheses, results and
calling convention. The v1.1 delivery boundary leaves the mathematical
APIs unchanged.

## Semantics

Start with a finite family in one world. The occurrence IDs distinguish
equal payloads. Enumeration gives an executable reference order. A caller
that allows multiple orders or representative choices supplies their
legality conditions. Filtering constrains membership, classification
partitions contributors and a section chooses what to display. These are
independent operations. An application can observe the entire layout or
erase information, for example by asking only for a count.

Foundations owns execution, worlds, contracts, histories, deferred values,
search and replay. Bind a source before interpreting a decision whose
meaning depends on that source. Lower decisions at caller-selected sites.
One history must justify all observations made together. Preserve values,
failures and gaps under the relevant world restrictions. When replacing
a reader with a cheaper one, give the decoder and prove its equation for
every admissible input. For example, a count determines whether a page
is empty but cannot identify its first row.

The application owns typing, comparison policy, null handling, conversions,
error behavior, evaluation order, choice addresses and applicable contracts.
This version excludes a SQL evaluator, query planner, automatic reader
derivation, general window frames, recursion machinery, cache invalidation
and additional index types.

## Delivery and dependencies

Ship `packages/belay-relational` as Lake package `belayRelational`, with
the repository Lean pin, manifest, README and a self-contained copy of the
contract. Only require `belayFoundations` from `../belay-foundations`.
Use library and file root `BelayRelational`, globs `BelayRelational` and
`BelayRelational.+`, and declaration namespace `Belay.Relational`.
Keep the disjoint file root when used together with Belay and its SQL model.
Put external clients and fixtures in `tests/relational`, Lake package
`relationalTests`, library `RelationalTests`, requiring the new package.
The library excludes Mathlib, SQL types, dialect choices and test imports.

**Standalone delivery.** Follow the normative [SQLite comparison contract](SQLite.md).
The external test package also requires `belaySqliteModel`. Only the tests
depend on both packages. Production migration and its design are separate.

## Public imports

`BelayRelational.lean` imports only Finite and Order. Each row has a definition
root and a Laws root importing its own definitions plus the last column.
Names are relative to `BelayRelational`, F denotes `BelayFoundations` and Init
is implicit. Order.Partition imports Order and Keys. Order.Page imports only Init.

| Module | Definition imports | Additional Laws imports |
|---|---|---|
| Finite | F.Math.ListModel | — |
| Keys | Finite | Finite.Laws, F.Math.Summary |
| Order | Finite, F.Deferred, Order.Page | Order.Partition, Keys.Laws |
| Demand | F.Collection.Request | F.Claim |
| Observation | F.Math.Summary, F.Core | F.Claim, F.Collection.Request |
| Index | Keys, Std.Data.HashMap.Basic | Keys.Laws, Observation, Std.Data.HashMap.Lemmas |
| Aggregate | Order, F.Math.Fold | Order.Laws |

Expose `Layout.partition` in Order.Partition and `cut`, `cut_eq` and `windowPage` in Order.Page.
Keep construction lemmas with definitions when needed. Put Ranking.respects,
Ranking.peer_convex, Rule.enough, merge_iff, contract, conserve, appendOne,
removeHead and slide in their Laws files. Executable join lives in Index.
Index.Laws adds joinRule, a certified decoder whose proof needs Valid.join.
Clients executing join need no Observation or Laws import. Use Foundations primitives directly
when they suffice. Keep call-site addresses and contracts in the application.

## Mathematical obligations

| Module | Required behavior and adversarial checks |
|---|---|
| [Finite](Finite.md) | Use Foundations occurrences and unique active domains. Preserve sparse IDs across restriction and projection, tag unions, pair local child paths in dependent expansion. Check empty types, absent versus present missing payloads, duplicate rows and the list, bag, support and first equations. |
| [Keys](Keys.md) | Keep equivalences explicit. Separate exact classification from candidate coverage. Partition all active occurrences once. Prove bounded selection complete and repeated projections coherent. Reject fabricated representative fields and strict nullable equality as an equivalence. |
| [Order](Order.md) | Require permutation of whole occurrences and Foundations legality on IDs. Prove sorted realization and coverage over all seeds, peer intervals, clipped pages and tie sensitivity. Check pins, width bounds, peer swaps and the leading rejected row counterexample. |
| [Demand](Demand.md) | Lower at caller-owned typed sites. Known values ask nothing. Preserve the same assignment through observations. Establish joint realizability with Sat, including heterogeneous and repeated sites, inconsistent evidence and an isolated-outcome substitution that fails in context. |
| [Observation](Observation.md) | Supply executable decoders and equations. Compose, restrict, pair and lift through programs. Prove contextual substitution and gap-preserving transfer. Keep the eight-world fixture at 24 eager and 12 adaptive requests with equal answers for arbitrary bounds. |
| [Index](Index.md) | Preserve source order and multiplicity per key. Recheck coarse buckets with coverage. Check physical collisions, absent blockers, repeated IDs across distinct inputs, stale keys and shared-world equality. Verify 4,096 matches at 4,096, 32,768 and 262,144 candidate pairs. |
| [Aggregate](Aggregate.md) | Reuse Combine and finite expansion. Prove exact sum and contributor count, initialization, in-bounds removal, insertion, every output position, length and finalizer fusion for the shipped array loop. Test missing values, cancellation, negative totals, width one, oversized widths, empty input and values beyond signed 64-bit. |

The [extension signatures](Signatures.md) are normative. Check types and
module ownership with the pinned compiler. Definitions must support the
definitions-only client without Laws. The following requirements apply across modules.

* **B1.** Keep single-bucket coverage conditional. For scalar WHERE NOT IN,
  prepare right-side emptiness and a global missing-key flag alongside the
  exact index. The external client must prove retention on
  arbitrary inputs and at most one further bucket probe per left row. Exercise
  4,096 distinct keys plus a NULL, a miss and an empty right side. This
  observation merges FALSE and UNKNOWN. Projected truth requires a separate law.
* **B2.** Preallocate the rolling result to the input size. Use exact Int and
  Nat. Prove agreement with fresh checked 64-bit scans assuming every partial
  sum of every frame fits. If eviction or insertion uses bounded arithmetic,
  certify those transitions too. Exhibit equal summaries with unequal overflow
  using `[max,1,−1]` and `[max,0,0]` for `max = 2^63 − 1`. Keep overflow,
  NULL finalization, floating
  arithmetic and NaN policy in the consumer. Fall back when premises fail.
* **B3.** Include a finite section decoder and completeness in Keys, a bounded
  peer permutation decoder, both directions of coverage and the concrete sort
  reduction law in Order. Return a free unpinned Layout from Peers.arrange.
  Keep Peers.perm with construction. Put coverage and reduction in Laws.
  Bind the dynamic input through Demand. Prove the two-stage outcome equation for input and display
  contracts, including empty input and N-way ties. Distinguish shared codes
  from shared IDs after a change of input. Keep search bounds input-dependent.
* **B4.** Use first encounter for labels, preserving prefix under append.
  Check `[1,2,1]` gives `[1,2]`. One section per shared decision suffices.
  Give readers slots, constrain eligible picks and joint assignments, and
  preserve all aggregate contributors. Check grouping,
  including decidable equivalence via quotient, and distinguish zero keyed
  groups from one ungrouped empty aggregate. Group enumeration gives no SQL
  ordering guarantee. Use the bounded page contract in A3.
* **B5.** Reuse Occurrence, Weighted.Domain, Summary, Combine and Deferred.
  Package Layout.view with Layout.valid of type ListModel.ValidOrder.
  Keep executable decoders where image factorization alone is insufficient.
  For shared decisions require equality in each admitted world, preserving
  failures and gaps. For hidden alternatives prove both inclusions for
  equivalence. Justify weaker observations against their continuations.
