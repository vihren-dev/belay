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
- 2026-11-30: slice 1, generic module `Certificates/` (D7, D8). The interface `Step` with its law
  `Step.Lawful` (`Step.lean`), the certainty test (`Certainty.lean`), the four combinators with
  their laws: `Step.chain` (`Chain.lean`), `Step.each` (`Each.lean`), `Step.pair` and its fold
  `Step.all` (`Pair.lean`), `Step.once` (`Once.lean`); Level 1 `Step.checkWith` (`Check.lean`),
  the bounded search (`Search.lean`), finders (`Finder.lean`) and their composition
  (`FinderCombinators.lean`); examples in `CertificateExamples.lean`, `CheckExamples.lean` and
  `FinderExamples.lean`. New test `tests/model_certificate_imports_test.py` (also: no file of laws
  imports a finder), with the helpers of `tests/model_bag_imports_test.py`; the axiom test names
  the main certificate theorems. Tests: `just dev-build`, `lake build` of the three example
  modules, `python3 -m pytest tests/model_bag_imports_test.py
  tests/model_certificate_imports_test.py tests/model_bag_axioms_test.py
  tests/test_model_package.py -k "not installed"`, and `python3 -m pytest -m "not mutants"
  tests/test_test_ownership.py tests/test_nix_test_targets.py tests/test_ci_scope.py
  tests/test_recipe_limits.py` for the new entry in `tests/nix_suites.json`.

## Proposed deviation from ADR 0035 D3

- Proposed deviation from D3, pending an owner decision: `Bag.groupBy` takes the proof that the
  relation is an equivalence:
  `groupBy (same : α → α → Bool) (equivalence : Equivalence fun a b => same a b = true) :
  Bag α → Bag (Bag α)`. D3 gives the type `(α → α → Bool) → Bag α → Bag (Bag α)`. A function on
  bags must give one value for each arrangement, and the groups of a relation that is not an
  equivalence depend on the arrangement, so the definition needs the proof. The kernel ignores
  the proof, so `decide +kernel` evaluates the groups.

## Decisions of slice 1 that the ADR does not fix

- The interface is a structure `Step Input Choice Run Source Result` with the fields `form`,
  `shown`, `meaning`, `valid`, `default` and `stepWith`; its law is the separate structure
  `Step.Lawful` (`meaning_iff` and `valid_default`). The law constrains the meaning only on the
  forms of the inputs of the evaluator.
- A combinator is a step: a certificate of a composed step is the tuple of the choices of its
  parts (pairs and lists), so `checkWith`, the search and the finders apply to each composed step.
- `Step.pair` and `Step.all` take one input; their laws need the same form for the parts. A pair
  over different parts of an input is a chain of a projection (`Step.det`) and a pair.
- `Step.once` is a chain of `Step.keepInput` and `Step.readBlock`. The block is a family of steps
  indexed by the run of the choosing step; its conditions (`Step.BlockLawful`) need one `form`,
  one `shown` and a meaning `meaningAt` of the chosen result for each member of the family.
- `checkWith` compares with an argument `same : T → T → Bool` (canonical equality in slice 2), and
  `Step.Permitted s same l out` is "a permitted result compares the same as `out`".
- The search returns `SearchOutcome` (`found c`, `exhausted`, `stoppedAtLimit`); the limit counts
  checks. A finder proposes lists (decoded choices first, then candidates). Composed finders take
  a function for the parts of a result where the whole result does not give them (`middle`,
  `split`). The decoders of `Finder.each` and `Finder.all` can repeat candidates.
- Certainty tests have no combinators in slice 1; slice 2 gives the test of each step.

## How a failing step fits (D6)

A run that fails is a run value, not a missing run. The plan for slice 2 is a run type that holds a
fault and a value (for example the fallback value that the evaluator gives today with its fault), so
the exact law of `Step.Lawful` holds for the value. `checkWith` takes `fails : R → Bool`, which
reads the fault and rejects a failing run; `Step.checkWith_sound` holds for each `fails`, and
`Step.checkWith_complete` needs that no valid choice fails (D6, first case). In a chain, the run of
the first step is the input of the second, so its fault reaches the second step, which can keep it
in its own run.

## Where the interface may not carry a step of D4 or D5

- A step whose meaning cannot give a result for a failing run: the law is exact over the value of
  each valid run, including failing runs. If the meaning of SQLite has no result for such a run,
  the step needs the run type above, or a weaker law (soundness for runs that do not fail).
- A step whose validity depends on a later step, or a choice shared across blocks that `once` does
  not index: `once` shares a choice only with one block on the same input.
- `Step.pair` and `Step.all` need equal forms; the operands of a compound with different inputs
  need a projection chain first.
- Steps that differ in their choice type cannot be in one `Step.all` list; they need nested pairs.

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
- `Step.lawful_chain`: for each pair of lawful steps whose link is pointwise
  (`s₂.form r = s₁.shown r`). `Step.lawful_each`: for each lawful step. `Step.lawful_pair`: for
  each two lawful steps with equal forms. `Step.lawful_all`: for each list of lawful steps with one
  form. `Step.lawful_once`: for each lawful choosing step and each family that meets
  `Step.BlockLawful`, whose conditions need the meaning only on the forms of the inputs.
- `Step.lawful_det`: an equivalence, not only one direction.
- `Step.checkWith_sound`: for each `fails` and `same`; `Step.checkWith_complete`: for each reflexive
  `same` and input on which no valid choice fails.
- `search_found`, `search_exhausted`, `search_stopped`, `search_ne_stopped`: for each Boolean check,
  limit and list of candidates. `Step.searchWith_found` and `Finder.search_found`: for each finder.
