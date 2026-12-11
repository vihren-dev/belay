import Belay.Sqlite.Model.Schema.Dispatch.ResolveStatementForms

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every context, catalog, name, definitions, constraints, options and resolved statement that
{name}`resolveCreateTable` gives: the statement is a prepare error, or a CREATE TABLE. In plain words,
a CREATE TABLE is refused or it runs. Proof sketch: every branch of the resolver gives a prepare error or
the CREATE TABLE (the branches that end the run give no statement). -/
theorem resolveCreateTable_form (context : ResolveContext) (catalog after : Catalog)
    (name : Identifier) (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) (statement : Resolved.Statement)
    (ok : resolveCreateTable context catalog name columns constraints options = .ok (statement, after)) :
    (∃ error, statement = .prepareError error) ∨ ∃ target created table, statement = .createTable target created table := by
  unfold resolveCreateTable at ok
  simp only [issueResolution, prepareError, restrict] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact .inr ⟨_, _, _, rfl⟩)
    | (cases ok; exact .inl ⟨_, rfl⟩)
    | (cases ok; done)

end Belay.Sqlite.Model
