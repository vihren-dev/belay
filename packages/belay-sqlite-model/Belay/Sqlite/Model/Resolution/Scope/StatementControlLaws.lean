module

import all Belay.Sqlite.Model.Resolution.Scope.StatementCatalog
public import Belay.Sqlite.Model.Resolution.Scope.StatementCatalog

public section

set_option doc.verso true

/-! Control statements and settings preserve the catalog. -/

namespace Belay.Sqlite.Model

/-- For every statement that is transaction control or a setting ({name}`Resolved.Statement.isControl`) and
every catalog, {name}`Resolved.Statement.applyCatalog` gives the catalog. Proof sketch: a case for each
control statement; the others contradict the premise. -/
theorem Resolved.Statement.applyCatalog_of_control {statement : Resolved.Statement}
    (control : statement.isControl = true) (catalog : Catalog) : statement.applyCatalog catalog = catalog := by
  cases statement <;> first | rfl | cases control

/-- The two forms of a definition. Proof sketch: inspect the statement kind. -/
theorem Resolved.Statement.definition_cases {statement : Resolved.Statement}
    (definition : statement.kind = .definition) :
    (∃ position name table, statement = .createTable position name table) ∨
    (∃ position column refuses, statement = .addColumn position column refuses) := by
  cases statement <;> simp_all [Resolved.Statement.kind]

/-- BEGIN controls a transaction. Proof sketch: reduce the kind test. -/
theorem Resolved.Statement.kind_begin : Resolved.Statement.begin.kind = .control := by rfl

/-- DROP has the drop kind. Proof sketch: reduce the kind test. -/
theorem Resolved.Statement.kind_drop (positions : List Nat) (rules : Option Resolved.WriteRules) :
    (Resolved.Statement.drop positions rules).kind = .drop := by rfl

/-- Replacing the catalog is a rewrite. Proof sketch: reduce the kind test. -/
theorem Resolved.Statement.kind_rewrite (catalog : Catalog) :
    (Resolved.Statement.rewrite catalog).kind = .rewrite := by rfl

/-- Dropping a column rewrites the catalog. Proof sketch: reduce the kind test. -/
theorem Resolved.Statement.kind_dropColumn (table index : Nat) (catalog : Catalog) :
    (Resolved.Statement.dropColumn table index catalog).kind = .rewrite := by rfl

/-- Transaction boundaries are control statements. Proof sketch: each flag reduces to true. -/
theorem Resolved.Statement.control_flags :
    Resolved.Statement.begin.isControl = true ∧ Resolved.Statement.commit.isControl = true ∧
    Resolved.Statement.rollback.isControl = true := by
  exact ⟨rfl, rfl, rfl⟩

end Belay.Sqlite.Model
