# Status: query meaning composed over bags

Created 2026-11-30.
Task: [20261130-composable-bag-results.task.md](20261130-composable-bag-results.task.md).
Specification: [ADR 0035](../docs/adr/adr-0035-composable-bag-results.md). Status: OPEN, slice 1
in progress.

Relevant sources: `packages/belay-sqlite-model/Belay/Sqlite/Model/Bags/` (the bag module),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Certificates/` (new in slice 1),
`packages/belay-sqlite-model/Belay/Sqlite/Model/Queries/Evaluation/`,
`packages/belay-sqlite-model/Belay/Sqlite/Model/Shared/Execution/Output.lean`,
`tests/model_bag_imports_test.py`, `experiments/realizable-results/lean/`,
`experiments/membership-check/`.

## Progress

- 2026-11-30: the owner accepted ADR 0035. Two outcomes differ from the recommended options:
  the line guesses are no limit and do not stop the work (decision 6), and the capability score
  does not gate the ADR, with the losses of D13 accepted (decision 13, option (d)). Task and
  status files.
- 2026-11-30: slice 1, bag module (D3). New files `Bags/Traverse.lean` (`Bag.flatMap`,
  `Bag.traverse`), `Bags/GroupBy.lean` and `Bags/GroupByLaws.lean` (`Bag.groupBy`),
  `Bags/NDOrder.lean` (`ND.Certain`, inclusion with `bind_mono`, `bind_of_apply`) and
  `Bags/ChoiceSamples.lean` (the samples of the choice steps); examples in `BagExamples.lean`.
  No `Bag.pick` and no emptiness: no proof of the slice needs them. Tests: `just dev-build`,
  `python3 -m pytest tests/model_bag_imports_test.py tests/model_bag_axioms_test.py
  tests/test_model_package.py -k "not installed"`.
- 2026-11-30: refactor: findings of the review of 0ce352e6. Proof sketches for the bag lemmas
  that other proofs use, plain words for the order laws of `ND` and for `firstOfEach` and
  `distinct_sample`, docstring lines at most 100 characters, and the `groupBy` argument recorded
  as a proposed deviation. Tests: `just dev-build`.
- 2026-11-30: refactor: findings of the review of ff15a74c. The coverage property of
  `firstOfEach_isPick` in the order of `IsPick`, a proof sketch for `traverse_sample`, and a
  heading for the proposed deviation. Tests: `just dev-build`.

## Proposed deviation from ADR 0035 D3

- Proposed deviation from D3, pending an owner decision: `Bag.groupBy` takes the proof that the
  relation is an equivalence:
  `groupBy (same : α → α → Bool) (equivalence : Equivalence fun a b => same a b = true) :
  Bag α → Bag (Bag α)`. D3 gives the type `(α → α → Bool) → Bag α → Bag (Bag α)`. A function on
  bags must give one value for each arrangement, and the groups of a relation that is not an
  equivalence depend on the arrangement, so the definition needs the proof. The kernel ignores
  the proof, so `decide +kernel` evaluates the groups.

## General forms of the new statements

- `Bag.traverse_ofList`: for each `f : α → ND β` and list; the choice of a bag is the choice of any
  list of it (`List.mapM`). `Bag.mapM_apply` states `List.mapM` over `ND` for each function.
- `Bag.flatMap_ofList_ofList`, `Bag.product_eq_flatMap`: for each function and bags.
- `Bag.pick_map_perm`: for each equivalence, each function constant on classes, and any two picks
  of a list (not only `firstOfEach`). `Bag.filter_same_eq`: for each equivalence.
- `Bag.mem_groupBy`, `Bag.card_pos_of_mem_groupBy`: for each equivalence and bag.
- `Bag.groupBy_eq_of_partition`: for each partition of a list into classes, in any order of the
  classes and of the rows of each class; slice 2 can use it for `groups` of the evaluator.
- `ND.certain_iff`, `ND.certain_bind` (certainty of `f a` needed only for the results of `m`),
  `ND.bind_mono` (both arguments), `ND.bind_of_apply`: for each `ND` value.
- `Bag.map_arrange_sample`: for each list function over an arrangement; `take_sample`,
  `aggregate_sample`, `distinct_sample`, `Ranked.rank_sample` are its instances.
  `Ranked.window_sample`: for each window and list of tie groups.
