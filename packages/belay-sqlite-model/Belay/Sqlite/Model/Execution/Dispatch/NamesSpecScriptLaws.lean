module

public import Belay.Sqlite.Model.Execution.State.Resolve
import Belay.Sqlite.Model.Resolution.Ddl.StatementNameLaws
import all Belay.Sqlite.Model.Execution.State.Resolve

public section

set_option doc.verso true

/-! The script-level unique-names rule of resolution: a successful resolution of a script keeps the
folded names of the catalog unique, by induction with {lit}`resolveStatement_namesUnique`. -/

namespace Belay.Sqlite.Model

/-- For every context and script, suppose the folded names of tables, views and indexes
are jointly unique in the starting catalog. If the script resolves successfully,
these names are jointly unique in the resulting catalog. Trigger names are excluded.

Proof sketch: induct on the script and apply {name}`resolveStatement_namesUnique`
to each statement. -/
theorem resolve_namesUnique (context : ResolveContext) (catalog after : Catalog)
    (script : List Syntax.Statement) (statements : List Resolved.Statement)
    (unique : catalog.NamesUnique)
    (ok : resolve context catalog script = .resolved statements after) : after.NamesUnique := by
  have general : ∀ (script : List Syntax.Statement) index (state final : ResolveState) statements,
      state.NamesUnique → resolveFrom context index state script = .ok (statements, final) →
      final.NamesUnique := by
    intro script
    induction script with
    | nil => intro index state final statements unique ok; cases ok; exact unique
    | cons statement rest ih =>
      intro index state final statements unique ok
      simp only [resolveFrom, bind, Except.bind] at ok
      split at ok <;> try contradiction
      rename_i first hfirst
      split at ok <;> try contradiction
      rename_i later hlater
      cases ok
      exact ih _ _ _ _ (resolveStatement_namesUnique _ _ _ _ _ unique hfirst) hlater
  unfold resolve at ok
  split at ok <;> try contradiction
  rename_i result hresult
  cases ok
  exact (general _ _ _ _ _ (ResolveState.initial_namesUnique _ unique) hresult).current

end Belay.Sqlite.Model
