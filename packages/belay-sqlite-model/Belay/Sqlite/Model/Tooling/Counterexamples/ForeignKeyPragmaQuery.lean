import Belay.Sqlite.Model.Programs.StatementRunLaws.ForeignKeyPragmaQuery
import Belay.Sqlite.Model.Tooling.Counterexamples.OutputResultsLaws

set_option doc.verso true

/-! Foreign-key pragma row generation connected to the query statement that executes it.
Preparation remains a separate condition; empty generated rows do not establish compatible
parent schemas. -/

namespace Belay.Sqlite.Model

/-- For every list of ranked results: if {name}`Output.ofResults` of them has no rows, it is
{name}`Output.rows` of the result without groups. Proof sketch: each result has no rows, so its
canonical form has no groups ({name}`Bags.Ranked.canon_eq_nil_iff`), and the listed results are
that one empty result. -/
private theorem ofResults_empty (results : List (Bags.Ranked (List Value)))
    (empty : (Output.ofResults results).hasNoRows = true) : Output.ofResults results = .rows [] := by
  obtain ⟨nonempty, each⟩ := (Output.hasNoRows_ofResults results).mp empty
  have canon : results.map Bags.Ranked.canon = results.map fun _ => [] :=
    List.map_congr_left fun result member => (Bags.Ranked.canon_eq_nil_iff result).mpr (each result member)
  cases results with
  | nil => contradiction
  | cons first rest =>
    have erased : (([] : Bags.Ranked (List Value)) :: rest.map fun _ => []).eraseDups = [[]] := by
      simp [List.eraseDups_cons, List.filter_map, Function.comp_def]
      rw [List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true]
      rfl
    simp [Output.ofResults, Output.listedResults, canon, erased, Bags.stableSort, Bags.insertStable]

/-- For every connection, table choice, statement index and values, the prepared foreign-key
pragma returns exactly one empty row result if and only if its generated rows are empty.
An error or model restriction never satisfies either side. Proof sketch: the no-row law above,
then the canonical query output collapses empty alternatives to one empty result. -/
theorem resolvedStepOutput_keyCheck_empty (index : Nat) (connection : Connection)
    (parameters : List Value) (table : Option Nat) :
    resolvedStepOutput none index connection parameters (keyCheckQuery table) = .rows [] ↔
      (Resolved.PragmaRows.foreignKeyCheck table).rowsOn connection.state.database = some [] := by
  constructor
  · intro empty
    apply (resolvedStepOutput_keyCheck_hasNoRows index connection parameters table).mp
    rw [empty]
    rfl
  · intro generated
    have empty := (resolvedStepOutput_keyCheck_hasNoRows index connection parameters table).mpr generated
    let query := pragmaQuery (.foreignKeyCheck table) foreignKeyCheckNames
    change (resolvedStepOutput none index connection parameters (.query query [])).hasNoRows = true at empty
    change resolvedStepOutput none index connection parameters (.query query []) = .rows []
    have calm := keyCheckQuery_calm table
    rw [resolvedStepOutput_query index connection parameters query [] calm.readsClock (calm.firstUnknown _)] at empty ⊢
    split at empty
    · simp_all only [ite_true]
      unfold Resolved.Query.outputOn at empty ⊢
      repeat' split at empty
      all_goals simp_all only [Output.hasNoRows, Bool.false_eq_true, ite_false]
      all_goals exact ofResults_empty _ empty
    · simp [Output.hasNoRows] at empty

end Belay.Sqlite.Model
