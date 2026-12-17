module

public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyResolution
public import Belay.Sqlite.Model.Resolution.Write.WithWrite
import all Belay.Sqlite.Model.Resolution.Scope.ResolveState
import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyResolution
import all Belay.Sqlite.Model.Resolution.Write.WithWrite

public section

set_option doc.verso true

/-! Attaching trigger and foreign key rules preserves the statement kind and catalog. -/

namespace Belay.Sqlite.Model

/-- For every resolved statement and rules, the write with the rules
({name}`Resolved.Statement.withRules`) changes the catalog as the statement does and has its
form. Proof sketch: each constructor keeps every field that the two functions read. -/
theorem Resolved.Statement.withRules_same (statement : Resolved.Statement) (rules : Resolved.WriteRules) :
    (statement.withRules rules).applyCatalog = statement.applyCatalog ∧
      (statement.withRules rules).kind = statement.kind := by
  cases statement <;> exact ⟨rfl, rfl⟩

/-- For every context, state, resolution and result of {name}`ResolveState.withWrite`:
the result is a prepare error with the state unchanged, or comes from a statement of the
resolution with its catalog, with the same catalog change and form, and keeps the saved catalog
and the settings. Proof sketch: unfold the definition; each branch gives a prepare error with the
state, the statement, or the statement with rules, which keeps the catalog change and form
({name}`Resolved.Statement.withRules_same`). -/
theorem ResolveState.withWrite_cases {context : ResolveContext} {state next : ResolveState}
    {result : StatementResolution} {resolved : Resolved.Statement}
    (ok : state.withWrite context result = .ok (resolved, next)) :
    (∃ error, resolved = .prepareError error ∧ next = state) ∨
      ∃ statement catalog, result = .ok (statement, catalog) ∧ next = { state with catalog } ∧
        resolved.applyCatalog = statement.applyCatalog ∧ resolved.kind = statement.kind := by
  unfold ResolveState.withWrite ResolveState.withCatalog at ok
  rcases result with _ | ⟨statement, catalog⟩
  · cases ok
  · simp only [Except.map, bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; exact .inl ⟨_, rfl, rfl⟩)
      | (cases ok; exact .inr ⟨_, _, rfl, rfl, (Resolved.Statement.withRules_same _ _).1,
          (Resolved.Statement.withRules_same _ _).2⟩)
      | (cases ok; exact .inr ⟨_, _, rfl, rfl, rfl, rfl⟩)
      | cases ok

end Belay.Sqlite.Model
