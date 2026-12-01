import Belay.Sqlite.Model.Queries.Steps.BlockStep
import Belay.Sqlite.Model.Queries.Evaluation.PossibleResults

set_option doc.verso true

/-!
# A window that keeps no row

With {lit}`LIMIT 0` the window of OFFSET and LIMIT keeps no row, whatever the order of the rows
and whatever SQLite chooses before the window: the meaning of the block permits only the empty
result ({lit}`Query.blockStep_meaning_of_limit_zero`), and the list of the results of the
evaluator is the empty result only ({lit}`Query.possibleResults_of_limit_zero`). The test
{lit}`Query.windowEmpty` reads the bound {lit}`LIMIT` ({lit}`Query.boundLimit`), so it also holds
for {lit}`LIMIT ?` with the value 0.
-/

namespace Belay.Sqlite.Model.Bags.Ranked

variable {α : Type}

/-- For each offset {lit}`skip` and ranking {lit}`r`: the window with {lit}`LIMIT 0` permits only
the empty ranking. Proof sketch: induction on {lit}`r`; a skipped group shifts the offset, and the
first group that is not skipped meets the limit 0. -/
theorem window_zero (skip : Nat) (r : Ranked α) : r.window skip (some 0) = pure [] := by
  induction r generalizing skip with
  | nil => rfl
  | cons g gs ih =>
    simp only [window]
    split
    · exact ih _
    · rfl

/-- For each offset {lit}`skip` and list of groups {lit}`gs`: the window with {lit}`LIMIT 0` keeps
no group ({name}`windowLists`). Proof sketch: as {name}`window_zero`. -/
theorem windowLists_zero (skip : Nat) (gs : List (List α)) : windowLists skip (some 0) gs = [] := by
  induction gs generalizing skip with
  | nil => rfl
  | cons g gs ih =>
    simp only [windowLists]
    split
    · exact ih _
    · rfl

/-- For each offset {lit}`skip` and list of groups {lit}`gs`: the list of the results of the
window with {lit}`LIMIT 0` ({name}`windowResults`) is the empty ranking only. Proof sketch: as
{name}`window_zero`. -/
theorem windowResults_zero [DecidableEq (Bag α)] (skip : Nat) (gs : List (List α)) :
    windowResults skip (some 0) gs = [[]] := by
  induction gs generalizing skip with
  | nil => rfl
  | cons g gs ih =>
    simp only [windowResults]
    split
    · exact ih _
    · rfl

end Belay.Sqlite.Model.Bags.Ranked

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- Whether the window of a query keeps no row with the values of the context: the bound
{lit}`LIMIT` ({name}`Query.boundLimit`) is 0. This holds for {lit}`LIMIT 0` and for
{lit}`LIMIT ?` with the value 0. SQLite then does not read the {lit}`OFFSET`. -/
def Query.windowEmpty (context : EvalContext) (query : Query) : Bool :=
  query.boundLimit context.parameters == some (some 0)

/-- For each context and query without a {lit}`LIMIT` parameter: the window keeps no row
({name}`Query.windowEmpty`) exactly when the {lit}`LIMIT` is 0. Proof sketch: without a parameter,
the bound {lit}`LIMIT` ({name}`Query.boundLimit`) is the literal {lit}`LIMIT`. -/
theorem Query.windowEmpty_literal (context : EvalContext) {query : Query}
    (literal : query.limitParameter = none) :
    query.windowEmpty context = (query.limit == some 0) := by
  simp [Query.windowEmpty, Query.boundLimit, literal]

/-- For each context, query, query {lit}`bound` that {name}`Query.bindWindow` gives for it with the
values of the context: the window of {lit}`bound` keeps no row exactly when the window of the
query keeps no row ({name}`Query.windowEmpty`). Proof sketch: {lit}`bound` has the bound
{lit}`LIMIT` of the query as its literal {lit}`LIMIT`. -/
theorem Query.windowEmpty_bound {context : EvalContext} {query bound : Query}
    (found : query.bindWindow context.parameters = some bound) :
    bound.windowEmpty context = query.windowEmpty context := by
  simp only [Query.bindWindow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
  obtain ⟨limit, bound_limit, offset, -, rfl⟩ := found
  have literal : ({ query with limit, offset, limitParameter := none, offsetParameter := none } :
      Query).boundLimit context.parameters = some limit := rfl
  rw [Query.windowEmpty, Query.windowEmpty, literal, bound_limit]

/-- For each context, query with {lit}`LIMIT 0`, and source rows: the meaning of the block step on
the bag of the rows permits only the empty result. Proof sketch: the run of the block with each
choice ends with the window of {lit}`LIMIT 0`, which keeps no group
({name}`Ranked.windowLists_zero`), and the step is lawful ({name}`Query.blockStep_lawful`). -/
theorem Query.blockStep_meaning_of_limit_zero (context : EvalContext) {query : Query}
    (rows : List (List Value)) (zero : query.limit = some 0) :
    (query.blockStep context).meaning (Bag.ofList rows) = pure [] := by
  have empty : ∀ choice, (query.blockStep context).shown
      ((query.blockStep context).stepWith rows choice) = [] := by
    intro ⟨head, distinct, ties⟩
    show ((Step.orderTail _ _ _ query.limit _).stepWith _ (distinct, ties)).map Bag.ofList = []
    rw [Step.orderTail_stepWith, zero, Ranked.windowLists_zero]
    rfl
  have lawful := Query.blockStep_lawful context query
  refine ND.ext fun out => ?_
  rw [← Query.blockStep_form context query rows, lawful.meaning_iff, ND.pure_apply]
  constructor
  · rintro ⟨choice, -, rfl⟩
    exact empty choice
  · rintro rfl
    exact ⟨_, lawful.valid_default rows, (empty _).symm⟩

/-- For each context, query with {lit}`LIMIT 0`, and source rows: the list of the results of the
evaluator ({name}`Query.possibleResults`) is the empty result only. Proof sketch:
{name}`Ranked.windowResults_zero`. -/
theorem Query.possibleResults_of_limit_zero (context : EvalContext) {query : Query}
    (rows : List (List Value)) (zero : query.limit = some 0) :
    query.possibleResults context rows = [[]] := by
  rw [Query.possibleResults, zero, Ranked.windowResults_zero]
  rfl

end Belay.Sqlite.Model.Resolved
