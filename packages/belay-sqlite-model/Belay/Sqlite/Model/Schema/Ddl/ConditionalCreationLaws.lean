import Belay.Sqlite.Model.Schema.Ddl.ConditionalCreation
import Belay.Sqlite.Model.Queries.Preparation.ConditionalCreation

set_option doc.verso true

/-! Case proofs for CREATE TABLE and CREATE INDEX distinguish a skipped creation
from a successful creation without adding proofs to statement preparation. -/

namespace Belay.Sqlite.Model

/-- For every context, catalog, CREATE TABLE and flag: if {name}`resolveCreateTableIf` succeeds with
a statement and a catalog after it, then the statement is {lit}`.drop []` with
{lit}`catalog.drop []` after it, or {name}`resolveCreateTable` succeeds with the same statement and
catalog. Proof sketch: {name}`noOpOr_ok`. -/
theorem resolveCreateTableIf_cases {context : ResolveContext} {catalog after : Catalog} {name : Identifier}
    {columns : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {options : Syntax.TableOptions} {ifNotExists : Bool} {statement : Resolved.Statement}
    (ok : resolveCreateTableIf context catalog name columns constraints options ifNotExists = .ok (statement, after)) :
    (statement = .drop [] ∧ after = catalog.drop []) ∨
      resolveCreateTable context catalog name columns constraints options = .ok (statement, after) :=
  noOpOr_ok ok

/-- For every context, catalog, CREATE INDEX and flag: if {name}`resolveCreateIndexIf` succeeds with
a statement and a catalog after it, then the statement is {lit}`.drop []` with
{lit}`catalog.drop []` after it, or {name}`resolveCreateIndex` succeeds with the same statement and
catalog. Proof sketch: {name}`noOpOr_ok`. -/
theorem resolveCreateIndexIf_cases {context : ResolveContext} {catalog after : Catalog} {name : Identifier}
    {unique : Bool} {tableName : Identifier} {terms : List Syntax.OrderTerm} {filter : Option Syntax.Expr}
    {ifNotExists : Bool} {statement : Resolved.Statement}
    (ok : resolveCreateIndexIf context catalog name unique tableName terms filter ifNotExists = .ok (statement, after)) :
    (statement = .drop [] ∧ after = catalog.drop []) ∨
      resolveCreateIndex context catalog name unique tableName terms filter = .ok (statement, after) :=
  noOpOr_ok ok

/-- Without the clause, CREATE TABLE resolves with {name}`resolveCreateTable`. Proof sketch: the
condition is false by definition. -/
@[simp] theorem resolveCreateTableIf_false (context : ResolveContext) (catalog : Catalog) (name : Identifier)
    (columns : List Syntax.ColumnDefinition) (constraints : List Syntax.TableConstraint)
    (options : Syntax.TableOptions) :
    resolveCreateTableIf context catalog name columns constraints options false =
      resolveCreateTable context catalog name columns constraints options := rfl

/-- Without the clause, CREATE INDEX resolves with {name}`resolveCreateIndex`. Proof sketch: the
condition is false by definition. -/
@[simp] theorem resolveCreateIndexIf_false (context : ResolveContext) (catalog : Catalog) (name : Identifier)
    (unique : Bool) (tableName : Identifier) (terms : List Syntax.OrderTerm) (filter : Option Syntax.Expr) :
    resolveCreateIndexIf context catalog name unique tableName terms filter false =
      resolveCreateIndex context catalog name unique tableName terms filter := rfl

end Belay.Sqlite.Model
