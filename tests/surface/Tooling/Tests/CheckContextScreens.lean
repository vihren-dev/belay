import Belay

open Belay.Sqlite Lean Elab Std.Do

set_option doc.verso true

/-! The compiled query tests and the context assertions that the counterexample screen reads. -/

namespace CheckContextScreens

/-- A table without rows. The aggregate query lists an empty result. -/
def schema : Database := db! "CREATE TABLE t(k INTEGER, v TEXT);"

/-- The sample order of the two texts passes HAVING. -/
def forward : Database := db! "CREATE TABLE t(k INTEGER, v TEXT);
  INSERT INTO t VALUES (1,'a'), (2,'b');"

/-- The sample order of the same texts fails HAVING. -/
def backward : Database := db! "CREATE TABLE t(k INTEGER, v TEXT);
  INSERT INTO t VALUES (1,'b'), (2,'a');"

/-- The order of aggregation determines whether the query gives a row. -/
def filtered : Script := sql "SELECT count(*) FROM t HAVING group_concat(v) = 'a,b'"

/-- Read the initial table while the current database has an empty table. -/
def beforeFiltered : Script := sql "SELECT count(*) FROM before.t HAVING group_concat(v) = 'a,b'"

/-- Every database gives a row in the sample and in every permitted result. -/
def present : Prop := ∀ db : Database, Holds filtered db

/-- Every database has an empty sample and only empty permitted results. -/
def absent : Prop := ∀ db : Database, Empty filtered db

/-- For every initial database the query gives rows when the current table is empty. -/
def beforeContext : Prop := ∀ start : Database,
  Holds.inContextSince beforeFiltered start (ExecutionContext.initial schema {})

/-- Every fresh pure run succeeds, and the query gives rows on its initial database. -/
def pureSince : Prop := FreshEnsuresFrom (Sql.pure ()) (fun _ => True)
  fun start => andOk ⌜Holds filtered start⌝

/-- In every execution context the query gives rows. -/
def observed : Prop := ∀ c : ExecutionContext, Holds.inContext filtered c

/-- At every database, a true premise implies both row presence and falsehood. The second
conjunct refutes the claim even when the screen cannot decide row presence. -/
def both : Prop := ∀ db : Database, True → Holds filtered db ∧ False

/-- Read row presence on the reached database in a program postcondition. -/
def reached : Prop := ∀ db : Database,
  (Sql.pure ()).check (fun _ c => Holds.reached filtered c) (ExecutionContext.initial db {})

/-- Read row presence in the actual context in a program postcondition. -/
def inContext : Prop := ∀ db : Database,
  (Sql.pure ()).check (fun _ c => Holds.inContext filtered c) (ExecutionContext.initial db {})

/-- A fresh run must establish row presence on the reached database. -/
def oneState : Prop := (query filtered) ensures andOk (holds filtered)

/-- A fresh run must establish row presence in the two-state observation. -/
def twoState : Prop := (query filtered) ensuresFrom start => andOk (holdsSince start filtered)

/-- Check the assertion on the actual context of a successful run. -/
def actual : Prop := (query filtered) ensures ifOk (holdsInContext filtered)

/-- Check the two-state assertion on the actual context of a successful run. -/
def actualSince : Prop :=
  (query filtered) ensuresFrom start => ifOk (holdsInContextSince start filtered)

/-- If row presence fails, the pure migration succeeds and the premise holds. Its false
conclusion then gives a counterexample. -/
def domain : Prop := ∀ c : ExecutionContext,
  Migration.Domain (Sql.pure ()) (fun s => ¬ Holds.inContext filtered s) c → False

/-- Run each compiled screen on three databases. A failing sample must select the database and give
a kernel-checked refutation. A passing permitted sample must set the undecided flag. -/
elab "check_context_screens" : command => Command.liftTermElabM do
  let rows := [(true, false), (false, true), (true, false)]
  let empty := [(false, false), (true, false), (false, true)]
  let claims := [``present, ``observed, ``pureSince, ``reached, ``inContext, ``beforeContext,
    ``oneState, ``twoState, ``actual, ``actualSince, ``domain]
  for (claim, expectedFlags) in claims.map (·, rows) ++
      [(``absent, empty), (``both, List.replicate 3 (true, false))] do
    let screen ← try Check.compileScreens (mkConst claim) (mkConst ``Check.candidateEnvironment) #[]
      catch error => throwError "could not compile {claim}: {← error.toMessageData.toString}"
    for ((db, dbName), expected) in
        [(schema, ``schema), (forward, ``forward), (backward, ``backward)].zip expectedFlags do
      let flags := screen db .null
      unless flags == expected do
        throwError "the screen for {claim} returned {repr flags}, expected {repr expected}"
      if flags.1 then
        discard <| Check.refuteWitness (mkConst claim) { database := mkConst dbName }

set_option maxHeartbeats 4000000 in
check_context_screens

/-- The sample has a row. Other orders can still fail the predicate. -/
def passingClaim : Prop := Holds.inContext filtered (ExecutionContext.initial forward {})

/-- The sample lacks the claimed row. The original query supplies its SQLite replay. -/
def failingClaim : Prop := Holds.inContext filtered (ExecutionContext.initial backward {})

#sql_check passingClaim
#sql_check failingClaim

/-- Delimit the counterexample and its replay for each Hoare claim. -/
elab "check_hoare_replay " claim:ident " in " cmd:command : command => do
  logInfo m!"SQL-COMMAND-BEGIN {claim.getId}"
  Command.elabCommand cmd
  logInfo m!"SQL-COMMAND-END {claim.getId}:"

check_hoare_replay oneState in #sql_check oneState with (db := schema)
check_hoare_replay actual in #sql_check actual with (db := schema)
check_hoare_replay twoState in #sql_check twoState with (db := schema)
check_hoare_replay actualSince in #sql_check actualSince with (db := schema)

-- Run the public tests in compiled code on a listed result and on both permitted samples.
#eval [schema, forward, backward].map fun db =>
  ((Holds.test filtered db).outcome, (Empty.test filtered db).outcome,
    (Fails.test filtered db).outcome)

end CheckContextScreens
