# Findings: query results as bags

Date: 2026-11-28. Audience: designers and reviewers.
Task: [`plans/20261128-bag-results-adr.task.md`](../../plans/20261128-bag-results-adr.task.md).
ADR: [`docs/adr/adr-0034-bag-results.md`](../../docs/adr/adr-0034-bag-results.md).
Survey: [`docs/records/bag-results-integration-survey.md`](../../docs/records/bag-results-integration-survey.md).

This directory holds the experiments for the ADR of query results as bags: native SQLite
probes and a measurement of the kernel cost of three ways to decide the equality of two bags. It
also records two parts that the ADR replaced: the prototype of the bag module, which the model
package now has as the module `Belay.Sqlite.Model.Bags`, and a proof of what the model gave
before the ADR, which a model test of probe P0 replaces.

## How to reproduce

```console
nix-build experiments/bag-results/default.nix
```

The build uses the pinned Lean toolchain, the pinned model package and the pinned SQLite 3.51.0.
It runs the probes, requires exit status 1 of `sqlite3` (probes P15 and P16 end with a runtime
error), compares their output with `probes/probes.expected`, and measures the kernel cost. The
output directory has:

| File | Content |
| --- | --- |
| `kernel-cost.json` | the kernel times of `kernel_cost.py` |
| `model-path.txt`, `toolchain-path.txt`, `sqlite-path.txt` | the pinned store paths |

Until slice 2 of the ADR, the build also compiled each Lean file of this directory in import
order, failed on a warning or an error, audited the axioms of each theorem with a
`#print axioms` line (only `propext`, `Classical.choice` and `Quot.sound` were allowed), and
wrote `proofs.json`, a log of each module and the code lines of the Lean files (`lines.json`).
Slice 2 deleted the last Lean file of the directory, `CurrentOutputs.lean`, and these steps
with it.

The results below are from the Nix build
`/nix/store/726kbww46xp160lxvnjig4zkdvhp53xk-bag-results-experiments`, with the model package
of `main` at `1fb455ac`. After the merge of `main` at `73f2ad80` into this branch, the build
`/nix/store/pfpkd0hs585rf49ky2iqznc523qyz85f-bag-results-experiments` gives the same axioms of
the 62 audited theorems, the same probe output and the same code lines of each file. Its kernel
times through samples are 2.342 s for 100 rows and 9.096 s for 200 rows, and for normal-form
lists 2.349 s and 9.151 s.

## The outputs of the model before the ADR

`CurrentOutputs.lean` evaluated three queries of the guide's `customers` table with the pinned
model package (`PossibleResultsExamples.possible`):

- `SELECT name FROM customers` (`unordered`);
- `SELECT name FROM customers ORDER BY p`, where both rows have the same `p` (`tied`);
- `SELECT name FROM customers ORDER BY name` (`byName`).

`decide +kernel` proved that the three gave the same results, `[[ada], [bob]]`
(`unordered_eq_byName`, `tied_eq_byName`), and that `Output.ofResults` gave the same output for
them (`outputs_equal`). Native SQLite gives `bob, ada` for the first two queries and `ada, bob`
for the third (probe P0). So the output did not record which order SQLite promises.

Slice 2 of the ADR made the outputs ranked results and deleted `CurrentOutputs.lean`. A model
test of the three queries replaces it, in
[`PossibleResultsExamples.lean`](../../packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Dispatch/PossibleResultsExamples.lean):
the query without ORDER BY and the query with the tied `ORDER BY p` give equal outputs, one tie
group `{ada, bob}`, and the query with `ORDER BY name` gives two groups, `ada` then `bob`.

## Native probes

`probes/probes.sql` runs on the pinned SQLite 3.51.0, and `probes/run-probes.sh` compares the
output with `probes/probes.expected`. Each probe runs one query under two plans (`NOT INDEXED`
and `INDEXED BY`), or shows the plan with `EXPLAIN QUERY PLAN`. The probes show what one build
does for one or a few plans. They do not show what SQLite promises; the ADR cites the SQLite
documentation for that.

| Probe | What it runs | What the build gives |
| --- | --- | --- |
| P0 | the three queries of the model test of P0 | `bob, ada`; `bob, ada`; `ada, bob` |
| P1 | `LIMIT 1` without ORDER BY | `bob` for the rowid scan, `ada` for the index scan |
| P2 | rows without ORDER BY and with ORDER BY | `bob, ada, cy` and `ada, bob, cy` |
| P3 | `ORDER BY p` with a tie of two rows | `bob, ada, cy`, then `ada, bob, cy` |
| P4 | `DISTINCT name COLLATE NOCASE` over `a`, `A`, `b` | `a, b`, then `A, b` |
| P5 | `GROUP BY name COLLATE NOCASE` over the same rows | `a\|2`, then `A\|2` |
| P6 | `group_concat(name)` | `bob,ada,cy`, then `ada,bob,cy`; with `ORDER BY name DESC` in the aggregate, `cy,bob,ada` |
| P7 | `sum`, `total`, `avg` of `1e308, 1e308, -1e308` | `Inf` for all three, then `1.0e+308`, `1.0e+308`, `3.33333333333333e+307` |
| P8 | `sum` of `1e16, 1, -1e16, 1` | `2.0` for both plans |
| P9 | a CTE with `LIMIT 1` that the query reads two times, with each materialization hint | `ada\|ada`; the plan materializes the CTE one time in all three forms |
| P10 | a scalar subquery with `LIMIT 1`, uncorrelated, then correlated | the uncorrelated subquery runs one time (`ada` for each row); the correlated one runs for each outer row (`ada`, `bob`, `ada`) |
| P11 | a scalar subquery with ORDER BY | the first row of the order: `ada`, then `cy` |
| P12 | ORDER BY in a FROM subquery of one source | the outer `group_concat` and the outer rows follow the order of the subquery |
| P13 | ORDER BY in a FROM subquery that is part of a join | the outer rows do not follow it: `ada, bob, cy` for `ORDER BY name DESC` |
| P14 | ORDER BY in an IN subquery and an EXISTS subquery | the results do not depend on it |
| P15 | `1 IN (SELECT … ORDER BY abs(-9223372036854775808))` | `integer overflow` for a column without an index; `1` for the rowid, where the plan does not compute the key |
| P16 | `sum` of `9223372036854775807, 1, -1` | `integer overflow` for the rowid scan, `9223372036854775807` for the index scan |

## Prototype of the bag module

`Bags/` was a prototype of the bag module. It imported only the Lean core library and no model
code, and it proved its laws for any type of rows. The namespace was `BagResults`. Each audited
theorem had a `#print axioms` line after it; the Nix build recorded the axioms of each in
`proofs.json`.

Slice 1 of the ADR moved the definitions and laws of the prototype, without `Select.lean` and
`Examples.lean`, into the model package
([`Belay/Sqlite/Model/Bags/`](../../packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/)) and
deleted `Bags/`. The last recorded Nix build that audits the prototype is
`/nix/store/pfpkd0hs585rf49ky2iqznc523qyz85f-bag-results-experiments`, of commit `8e2fffe7` of
pull request #491. Commit `7726574c` is the last revision with the prototype. The commits from
`8e2fffe7` to `7726574c` change no file of this directory and no file of the model package, so
the build of `7726574c` is the same build. This section describes the prototype at these
revisions.

| File | Content |
| --- | --- |
| `ND.lean` | `ND α := α → Prop`, the results that SQLite may give, with a lawful monad |
| `Bag.lean`, `Algebra.lean` | `Bag α`, the quotient of lists by permutation; `map`, `filter`, UNION ALL (`++`), `product`, `card`, membership, decidable equality; their laws |
| `Arrange.lean` | `Bag.arrange b : ND (List α)`, the lists of the rows of `b` in each order: the one source of nondeterminism |
| `Choice.lean` | LIMIT without ORDER BY (`Bag.take`), sub-bags (`Bag.Sub`), and aggregates that read an order (`Bag.aggregate`) |
| `Distinct.lean` | DISTINCT under a collation (`Bag.distinct`): the first row of each class in an arrangement |
| `Ranked.lean`, `TieGroups.lean`, `Rank.lean` | `Ranked α := List (Bag α)`, tie groups in order; the lists that a ranking permits (`Ranked.arrange`); ORDER BY (`Ranked.rank`) by a total preorder |
| `Slice.lean`, `Window.lean`, `SqliteWindow.lean` | OFFSET and LIMIT on lists (`slice`) and over ranked rows (`Ranked.window`); SQLite's integer OFFSET and LIMIT (`sqliteOffset`, `sqliteLimit`) |
| `Canonical.lean`, `CanonicalUnique.lean` | the canonical form of ranked rows (`Ranked.canon`) |
| `Equivalence.lean` | the lists that an application can read (`observe`) and the equivalence of two results (`Equivalent`) |
| `Sample.lean` | the insertion sort of the model (`stableSort`) and its laws; a sort order (`SortOrder`); the sample of a bag, its rows sorted (`Bag.sample`), and the decision of equality through samples (`Bag.decEqBySample`) |
| `Select.lean` | a single-table SELECT, as an example of composition: WHERE, ORDER BY on the input rows, the window, then a total projection |
| `Examples.lean` | `decide +kernel` on equalities of small literal bags with both decisions, and `decide` with the decision by `List.Perm`; samples of bags of natural numbers |

The theorems for the points of the task file:

- **The algebra of bags.** `Bag.filter_filter`, `Bag.map_map`, `Bag.filter_map`,
  `Bag.filter_append`, `Bag.map_append`, `Bag.append_comm`, `Bag.append_assoc`,
  `Bag.card_filter_le`, `Bag.filter_product`, `Bag.filter_product_left`,
  `Bag.filter_product_right` and `Bag.card_product`.
- **LIMIT and OFFSET without ORDER BY.** `Bag.take_iff`: a result of LIMIT `n` is a sub-bag with
  `min n (card b)` rows, and each such sub-bag is a result. `Ranked.window_ofBag_iff` and
  `Ranked.window_sqlite_ofBag_iff`: with OFFSET, the result is a sub-bag of the bag with a
  determined number of rows; for SQLite's integers, a negative LIMIT is no limit, and a negative
  OFFSET is 0. `Bag.card_take` and `Ranked.card_window_sqlite` state the determined number of
  rows alone. `Bag.take_take` composes two limits, and `Bag.filter_take_not_comm` shows that
  WHERE and LIMIT do not commute.
- **ORDER BY.** `Ranked.rank_deterministic`: for a total and transitive order, ORDER BY gives
  one ranking, whatever the order of its input. `Ranked.toBag_rank`: the rows of each ranking
  are the input bag, so a reader that is a function of the bag of rows cannot see an ORDER BY
  without LIMIT. `Ranked.rank_arrange_of_all_tie` and `Ranked.observe_rank_trivial`: when all
  rows tie, the ranking permits each order of the rows.
- **OFFSET and LIMIT over ranked rows.** `Ranked.window_arrange`: the lists that the window
  permits are the slices of the lists that the ranking permits. A group that the window cuts on
  both sides keeps a sub-bag (`Bag.take_bind_arrange`). `Ranked.card_window_sqlite` applies
  SQLite's rules for negative values.
- **Canonical form.** `Ranked.arrange_eq_iff_canon`: two rankings permit the same lists if and
  only if their canonical forms are equal. `Ranked.canon` drops empty groups and splits a group
  whose rows are all equal into groups of one row (`Ranked.arrange_equal_rows` shows why).
- **Equivalence.** `equivalent_unordered`: two results whose every value is one tie group (a
  bag) are equivalent if and only if they permit the same bags. `equivalent_pure_iff`: two
  deterministic rankings are equivalent if and only if their canonical forms are equal.
  `equivalent_but_canonical_results_differ`: the result `[{a, b}]` and the choice between
  `[{a}, {b}]` and `[{b}, {a}]` are equivalent, but the sets of their canonical forms differ.
  So a comparison of outputs by data is sufficient for equivalence, but not necessary.
- **DISTINCT.** `Bag.distinct_deterministic`: DISTINCT is deterministic when the collation is
  equality on the rows of the bag. Under NOCASE, `a` and `A` are one class, and the row
  that stays is a choice (probe P4).
- **Aggregates.** `Bag.aggregate_of_perm`: an aggregate that gives equal results for each order
  of its rows is deterministic.
- **Sample.** `Bag.sample_eq_iff`: for a total, transitive and antisymmetric order, two bags
  are equal if and only if their samples are equal. `Bag.ofList_sample`: the sample is a list
  of the bag. `SortOrder.stableSort_eq_of_perm`: permutations have the same sort, so the sample
  is a function of the bag. The sample is a sorted list, not an order that SQLite promises.

At `8e2fffe7`, the Nix build audited 62 theorems: 58 of the prototype and 4 of
`CurrentOutputs.lean`. 24
depend on `propext`, `Classical.choice` and `Quot.sound`, 35 on `propext` and `Quot.sound`, 1 on
`propext` only (`stableSort_perm`), and 2 on no axiom (`Bag.arrange_nonempty` and
`equivalent_equivalence`).

## Kernel cost of three decisions

`kernel_cost.py` writes one Lean file for each case. Each file proves with `decide +kernel` that
the rows `row 0, …, row (n-1)` and the same rows in reverse order give equal bags. The rows have
two integer values, and the first value repeats, so the rows have ties. The three cases are:

- **quotient**: `Quotient (List.isSetoid (List Value))`, decided with `Quotient.decidableEq` and
  `List.decidablePerm`;
- **quotient with samples**: the same quotient, decided by the equality of the samples of the
  two bags: the normal form of a list of the bag, through `Quotient.lift` with
  `normalForm_eq_iff_perm`;
- **normal form**: equality of the normal forms of the two lists.

The normal form is an insertion sort by `Resolved.compareRows`. The script defines it, as the
bag module's sort by the model's row order (`Resolved.rowOrder`). The times below are from a
build in which the model had this sort as `Resolved.normalForm`; slice 2 deleted it from the
model, because ranked results replace it.

Each time is the best wall time of three runs, minus the best wall time of a baseline file with
the same imports and definitions but no proof (0.221 s).

| Rows | Quotient | With samples | Normal form |
| ---: | ---: | ---: | ---: |
| 10 | 0.033 s | 0.040 s | 0.037 s |
| 50 | 0.810 s | 0.655 s | 0.681 s |
| 100 | 3.276 s | 2.507 s | 2.428 s |
| 200 | 13.261 s | 9.359 s | 9.144 s |

All three are quadratic in the number of rows. The decision by `List.Perm` costs about 1.4 times
the normal form for 100 and 200 rows. The decision through samples computes the normal forms of
a list of each bag and compares them, the same work as the comparison of normal-form lists. In
this build, it took 3% more time for 100 rows and 2% more for 200 rows. Two earlier builds of
this experiment gave 2.384 s and 2.342 s, 9.081 s and 9.125 s
(`/nix/store/rk6zrfnfpw5ybgnkjj7adfwhljvw1nhy-bag-results-experiments`), and
2.375 s and 2.362 s, 9.099 s and 9.167 s
(`/nix/store/2v81bm3h3cdm7402724r0xqb2rk0pwz9-bag-results-experiments`). So for this benchmark,
one equality of two bags, the quotient with samples costs about as much as normal-form
lists. For 10 rows the three are equal within the noise.

## Code lines

The Nix build counted the code lines of the Lean files with scc 3.7.0, the counter of the
[simplification goal](../../docs/development/lean-simplification-goal.md) (`lines.json`, the sum
of the `Code` field). At `8e2fffe7` it counted 1,343 lines in 19 files. `CurrentOutputs.lean`
had 21 of them, and the prototype `Bags/` had 1,322 in 18 files. The largest files were
`CanonicalUnique.lean` (123), `SqliteWindow.lean` (110), `Rank.lean` (102) and `TieGroups.lean`
(102). `Sample.lean` had 86: about 58 for the sort and its laws, which the model had too, and 28
for the sort order and the sample.

The simplification goal counts the code under `experiments/` as maintained code. Slice 1 of the
ADR moved the prototype into the model package as the bag module and deleted `Bags/`; the
section on the prototype gives the last revision at which this Nix build replays all of the
evidence. Slice 2 deleted `CurrentOutputs.lean`, which a model test of P0 replaces, so the
directory has no Lean file, and this Nix build keeps only the probes and the kernel cost. The
findings, the probes and their script stay as the evidence of the ADR (ADR 0034, D8).

## Limits

- The probes show one build and one or two plans for each query; they do not show what SQLite
  promises.
- The prototype used Lean's `List.Perm` and its quotient, and it proved the laws for any type of
  rows. It did not connect to the model's `Value` type or to its evaluator; slice 2 of the ADR
  does that.
- The kernel cost is the cost of one equality of two bags. A model test that enumerates many
  choices decides many such equalities.
