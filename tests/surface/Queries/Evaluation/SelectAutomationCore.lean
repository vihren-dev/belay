import Belay

set_option doc.verso true
set_option sql.check false

/-! Bounded experiments for ADR 0027. These facts concern the existing pure SELECT
functions. Execution, faults and all permitted outputs are separate obligations. -/

namespace SelectAutomation
open Belay.Sqlite
open Belay.Sqlite.Model.Resolved

/-- A column projection with an optional SQL condition, for the pure phase experiments. -/
def projection (condition : Option Expr := none) : Query :=
  Query.simple [] condition [.scalar (.column 0)] ["value"]

/-- For every source list and condition, the projection has exactly one result row per
retained source row, including duplicate and empty rows. Proof sketch: the result law of a plain query without order or window maps each kept row to one result row. -/
theorem collection_count (context : EvalContext) (rows : List (List Value)) (condition : Option Expr) :
    ((projection condition).results context rows).length =
      (filtered context (projection condition) rows).length := by
  rw [Query.results_plain_unordered context rfl rfl rfl rfl rfl rfl]
  simp

/-- The pure projection retains two equal source rows; projection does not imply DISTINCT. -/
theorem duplicates_remain :
    (projection none).results (.bound []) [[.integer 7], [.integer 7]] =
      [[.integer 7], [.integer 7]] := by decide +kernel

/-- Every projected row comes from a source row for which the exact SQL truth test passed.
No condition on the input list is needed, and an empty result requires no row witness.
Proof sketch: the result law of a plain query without order or window, followed by membership in map and filter. -/
theorem where_fact (context : EvalContext) (condition : Expr) (rows : List (List Value))
    (row : List Value) (member : row ∈ (projection (some condition)).results context rows) :
    ∃ source ∈ rows, truthy (condition.eval context source) = true ∧
      row = [source.getD 0 .null] := by
  simp only [projection] at member
  rw [Query.results_plain_unordered context rfl rfl rfl rfl rfl rfl] at member
  unfold Query.rowOutput at member
  obtain ⟨source, kept, rfl⟩ := List.mem_map.mp member
  obtain ⟨original, accepted⟩ := (mem_filtered context _ rows source).mp kept
  exact ⟨source, original, accepted, rfl⟩

/-- For every source list, WHERE IS NOT NULL establishes non-NULL in the projected
cell without a schema assumption. No source row or cell existence is assumed.
Proof sketch: the retained SQL truth test contradicts a NULL projected value. -/
theorem where_nonnull (context : EvalContext) (rows : List (List Value))
    (row : List Value)
    (member : row ∈ (projection (some (.isNull (.column 0) true))).results context rows) :
    ∃ value, row = [value] ∧ value ≠ .null := by
  obtain ⟨source, _, accepted, rfl⟩ := where_fact context _ rows row member
  refine ⟨source.getD 0 .null, rfl, ?_⟩
  intro isNull
  rw [Expr.eval_isNull, Expr.eval_column, isNull] at accepted
  cases accepted

/-- A count and a sum over the same source, for checking the empty-group boundary. -/
def aggregatePair : Query :=
  { (projection none) with
    aggregate := true
    columns := [.aggregate .countRows, .aggregate (.sum (.column 0))]
    names := ["count", "sum"] }

/-- An ungrouped aggregate emits a row for an empty source: count zero and NULL sum. -/
theorem aggregate_empty : aggregatePair.results (.bound []) [] = [[.integer 0, .null]] := by
  decide +kernel

/-- A one-row window with no ordering term, which can choose either source row. -/
def chooseOne : Query := { projection none with limit := some 1 }

/-- The window over the rows 1 and 2: the pure result is the row 1, and the model permits two
ranked results ({name}`Model.orderedResult`), in this order: the row 1, and the row 2. So the
representative pure result is only one of the two results. -/
theorem window_alternatives :
    chooseOne.results (.bound []) [[.integer 1], [.integer 2]] = [[.integer 1]] ∧
    chooseOne.possibleResults (.bound []) [[.integer 1], [.integer 2]] =
      [Model.orderedResult [[.integer 1]], Model.orderedResult [[.integer 2]]] := by decide +kernel

/-- For the window over the rows 1 and 2: each ranked result that the model permits has one row
in the bag of its rows ({name}`Model.Bags.Ranked.toBag`), and no cell of a row of the bag is NULL;
and not every permitted result has the bag of the rows of the representative pure result. This
compares whole bags and every alternative. -/
theorem every_window_result :
    (∀ result ∈ chooseOne.possibleResults (.bound []) [[.integer 1], [.integer 2]],
      result.toBag.card = 1 ∧ ∀ row ∈ result.toBag, ∀ value ∈ row, value ≠ .null) ∧
    ¬ (∀ result ∈ chooseOne.possibleResults (.bound []) [[.integer 1], [.integer 2]],
      result.toBag = Model.Bags.Bag.ofList (chooseOne.results (.bound []) [[.integer 1], [.integer 2]])) := by
  decide +kernel

#print axioms collection_count
#print axioms duplicates_remain
#print axioms where_fact
#print axioms where_nonnull
#print axioms aggregate_empty
#print axioms window_alternatives
#print axioms every_window_result

end SelectAutomation
