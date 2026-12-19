import SchemaStepLaws

set_option doc.verso true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

/-! A fixture module of {lit}`tests/surface_schema_script_test.py`: the laws of DROP TABLE (ADR 0017, S6, task
{lit}`20261027-schema-script-laws`) on the database of {lit}`SchemaStepLaws`. With foreign keys off the frame law keeps
the child, found by its name at the moved position. With foreign keys on the cascade empties the child, so the frame
law needs its premise, and the success law names the key run. -/

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
namespace SchemaDropExamples
open SchemaStepLaws


/-- The statement that drops the parent. -/
def dropParent : Syntax.Statement := .dropTable (name! "p") false

/-- The script text of the drop is the statement {lean}`dropParent`. -/
theorem dropParent_parses : statementOf (sql r"DROP TABLE p;") = dropParent := rfl

/-- With foreign keys off, the drop of the parent resolves to a drop of position 0 without rules. -/
theorem drop_resolves_plain : resolvesTo start dropParent (.drop [0] none) = true := by decide +kernel

/-- With foreign keys on, the same drop resolves to a drop with rules. -/
theorem drop_resolves_with_rules : resolvesShape enforcing dropParent (.dropWithRules [0]) = true := by
  decide +kernel

/-- Frame law of DROP TABLE with foreign keys off: the child is found by its name at position 0 after the drop of
the parent that stood before it, with the rows that it had at position 1. Proof sketch:
{name}`Database.tableNamed_drop_kept`; the kernel shows that the step continues and that the child had its three
rows at position 1. -/
theorem drop_off_keeps_the_child : ∀ output next others, stepOf start dropParent = .continued output next others →
    foundRows next.state.database (name! "c") =
      some (0, [(10, [.integer 10, .integer 1, .text [97]]), (11, [.integer 11, .integer 2, .text [98]]),
        (12, [.integer 12, .integer 2, .text [99]])]) := by
  intro output next others step
  obtain ⟨after, found⟩ := resolvesTo_sound drop_resolves_plain
  obtain ⟨table, present⟩ := tableNamed_exists (database := start.state.database) (name := name! "c") (position := 1)
    (by decide +kernel)
  change runScriptStep _ _ _ _ _ _ = _ at step
  rw [runScriptStep_dropPlain_eq found] at step
  cases step
  have kept := Database.tableNamed_drop_kept (positions := [0]) present (by decide +kernel)
  have rows := start_rows.2
  unfold foundRows at rows ⊢
  rw [present] at rows
  have moved : keptBelow [0] 1 = 0 := by decide +kernel
  simp only [Connection.withDatabase] at *
  have ordinary : start.state.database.dropWithSequence [0] = start.state.database.drop [0] := by decide +kernel
  rw [ordinary, kept, moved]
  simpa using rows

/-- Success law of DROP TABLE with foreign keys off: the database after is the database without the dropped
table and its rows. Proof sketch: {name}`runScriptStep_dropPlain_eq`. -/
theorem drop_off_removes_the_parent : ∀ output next others, stepOf start dropParent = .continued output next others →
    output.isError = false ∧ others = [] ∧ foundRows next.state.database (name! "p") = none := by
  intro output next others step
  obtain ⟨after, found⟩ := resolvesTo_sound drop_resolves_plain
  change runScriptStep _ _ _ _ _ _ = _ at step
  rw [runScriptStep_dropPlain_eq found] at step
  cases step
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

-- With foreign keys on

/-- Premise of the frame law of DROP TABLE: with foreign keys on, dropping the parent deletes the rows of the child
by the cascade. The child is found by its name at position 0 after the drop, with no rows, so the frame law does not
hold without the premise that foreign keys are off. Proof sketch: kernel evaluation of the step. -/
theorem drop_on_cascades_into_the_child : ∀ output next others, stepOf enforcing dropParent = .continued output next others →
    foundRows next.state.database (name! "c") = some (0, []) := by
  intro output next others step
  have kernel : (afterStep enforcing dropParent).map (fun after => foundRows after.state.database (name! "c")) =
      some (some (0, [])) := by decide +kernel
  rw [afterStep_of_continued step] at kernel
  simpa using kernel

/-- The success law of DROP TABLE with foreign keys on is the law of the key run: the catalog after is the catalog
without the dropped objects. The rows depend on the actions of the keys, which is why the law names the key run and
not the rows. Proof sketch: the successful effect in {name}`runScriptStep_dropWithRules_eq` has the catalog given by {name}`dropKeys_ok_catalog`. -/
theorem drop_on_removes_the_parent_from_the_catalog : ∀ output next others,
    stepOf enforcing dropParent = .continued output next others → output.isError = false →
      next.state.database.catalog = enforcing.state.database.catalog.drop [0] := by
  intro output next others step noError
  obtain ⟨rules, after, found⟩ := resolvesShape_dropWithRules (statement := dropParent) (connection := enforcing) (positions := [0]) drop_resolves_with_rules
  unfold stepOf at step
  rw [runScriptStep_dropWithRules_eq found] at step
  dsimp only at step
  repeat' first | split at step | contradiction
  all_goals cases step
  all_goals first | contradiction | exact dropKeys_ok_catalog (by assumption)

#print axioms drop_off_keeps_the_child
#print axioms drop_off_removes_the_parent
#print axioms drop_on_cascades_into_the_child
#print axioms drop_on_removes_the_parent_from_the_catalog


end SchemaDropExamples
