module

public import Belay.Sqlite.Model.Query.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Catalog.Exec
public import Belay.Sqlite.Model.Resolution.Exec

public section

set_option doc.verso true

/-! Outcomes distinguish successful execution, failure and an open transaction. -/

namespace Belay.Sqlite.Model

/-- The final database and transaction status. Use {lean}`Outcome.success`
for successful execution outside a transaction. -/
inductive Outcome where
  /-- Successful computation with its resulting database. The SQL executor uses
  a pending outcome when a transaction remains open. -/
  | success (database : Database)
  /-- A stopped statement at its zero-based position, with the resulting database. -/
  | failure (position : Nat) (reason : ExecutionError) (database : Database)
  /-- An open transaction's original storage, visible database and optional error. -/
  | pending (persisted visible : Database) (error : Option (Nat × ExecutionError))

/-- What one statement does to the database, without its position (ADR 0006): the
database after it, or the error with the database that the statement reached, which
the script decides to keep or not ({lit}`SqlState.publish`). For example, a FAIL failure
of an INSERT reaches the database with its earlier rows. -/
abbrev Effect := Except (ExecutionError × Database) Database

/-- The database of an effect: the database after it, or the database that its error
reached. -/
def effectDatabase : Effect → Database
  | .ok database => database
  | .error (_, database) => database

/-- Read the resulting visible database from every outcome, including an open
transaction. A separate accessor reads committed storage. -/
def Outcome.database : Outcome → Database
  | .success database | .failure _ _ database => database
  | .pending _ visible _ => visible

/-- Read the committed database: an open transaction exposes its original snapshot;
otherwise this is the visible {name}`Outcome.database`. -/
def Outcome.persistedDatabase : Outcome → Database
  | .pending persisted _ _ => persisted
  | outcome => outcome.database

end Belay.Sqlite.Model

end
