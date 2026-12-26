module

import all Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Context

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

/-- If a statement has kind definition, it is CREATE TABLE or ADD COLUMN.
Proof sketch: inspect the statement kind. -/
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

/-- Control covers transactions and settings. Proof sketch: compute the flag for
each resolved statement constructor. -/
theorem Resolved.Statement.isControl_eq (statement : Resolved.Statement) :
    statement.isControl = match statement with
      | .begin | .commit | .rollback | .setting .. => true
      | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger ..
      | .addColumn .. | .drop .. | .rewrite .. | .dropColumn ..
      | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete ..
      | .prepareError .. | .query .. => false := by cases statement <;> rfl

/-- The catalog transition for each resolved statement. Only schema statements
change the catalog. Proof sketch: compute the transition in each constructor. -/
theorem Resolved.Statement.applyCatalog_eq (statement : Resolved.Statement) (catalog : Catalog) :
    statement.applyCatalog catalog = match statement with
  | .createView _ name view => catalog.createView name view
  | .createTableAs _ name table _ _ _ => catalog.createTableWithSequence name table
  | .createTable _ name table => catalog.createTableWithSequence name table
  | .createIndex _ name index => catalog.createIndex name index
  | .createTrigger _ name trigger => catalog.createTrigger name trigger
  | .addColumn position column _ => catalog.addColumn position column
  | .drop positions _ => catalog.drop positions
  | .rewrite renamed => renamed
  | .dropColumn _ _ stored => stored
  | .begin | .commit | .rollback | .setting ..
  | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete ..
  | .prepareError .. | .query .. => catalog := by cases statement <;> rfl

/-- The control flag depends only on the statement kind.
Proof sketch: expand the flag and substitute the equal kind. -/
theorem Resolved.Statement.isControl_of_kind {first second : Resolved.Statement}
    (same : first.kind = second.kind) : first.isControl = second.isControl := by
  unfold Resolved.Statement.isControl
  rw [same]

end Belay.Sqlite.Model
