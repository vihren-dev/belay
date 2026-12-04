import SelectSumCases

set_option doc.verso true
set_option sql.check false

/-! Instances of the {lit}`sum` claims of A09 (ADR 0027): the claims of
{name}`SelectSumCases.sumCents_fails` and {name}`SelectSumCases.sumCents_check` on the ledgers
below, where {lit}`decide +kernel` checks the premise, and the free-input laws of {lit}`count(*)`
in the simp set {lit}`sql_simp`. When only some orders of the rows overflow, as in
{lit}`cancelLedger`, the run has no value, its one output is
{name}`Belay.Sqlite.Model.Output.unmodeled`, and no claim of A09 follows. -/

namespace SelectSumCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- A ledger with two rows of 4611686018427387904 (2 to the power 62): their sum, 2 to the power 63,
is more than the largest 64-bit integer. -/
def bigLedger : Database := db! r"
  CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents INTEGER);
  INSERT INTO ledger (id, cents) VALUES (1, 4611686018427387904), (2, 4611686018427387904);"

/-- A ledger with two small rows. -/
def smallLedger : Database := db! r"
  CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents INTEGER);
  INSERT INTO ledger (id, cents) VALUES (1, 10), (2, 20);"

/-- A ledger without a row. -/
def emptyLedger : Database := db! r"
  CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents INTEGER);"

/-- A ledger whose largest integer and then 1 leave the range, and whose last row, -1, brings the
final sum back into it. -/
def cancelLedger : Database := db! r"
  CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents INTEGER);
  INSERT INTO ledger (id, cents) VALUES (1, 9223372036854775807), (2, 1), (3, -1);"

/-- A ledger whose column {lit}`cents` is TEXT, with eleven rows {lit}`'0999999999999999999'`:
{lit}`sum` reads each text as the integer 999999999999999999, and the sum of eleven of them is more
than the largest 64-bit integer. -/
def textLedger : Database := db! r"
  CREATE TABLE ledger (id INTEGER PRIMARY KEY, cents TEXT);
  INSERT INTO ledger (id, cents) VALUES (1, '0999999999999999999'), (2, '0999999999999999999'),
    (3, '0999999999999999999'), (4, '0999999999999999999'), (5, '0999999999999999999'),
    (6, '0999999999999999999'), (7, '0999999999999999999'), (8, '0999999999999999999'),
    (9, '0999999999999999999'), (10, '0999999999999999999'), (11, '0999999999999999999');"

/-- The catalog table {lit}`ledger` of a database that has one. -/
def ledgerOf (db : Database)
    (present : (db.raw.catalog.findTable (name! "ledger")).isSome := by decide +kernel) :
    CatalogTable :=
  ((db.raw.catalog.findTable (name! "ledger")).get present).2

-- Two rows of 2 to the power 62: each order overflows, and the run fails with the code of
-- `integer overflow`.
example : Fails sumCents bigLedger ∧ ¬ Holds sumCents bigLedger ∧
    ¬ Belay.Sqlite.Empty sumCents bigLedger :=
  sumCents_fails bigLedger (position := 0) (index := 1) (table := ledgerOf bigLedger)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : (bigLedger.run (query sumCents sumCents_one)).returnsError
    (· = ExecutionError.integerOverflow.primaryCode) :=
  ((sumCents_overflow bigLedger Env.default (position := 0) (index := 1)
    (table := ledgerOf bigLedger) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ => True) _).2).mpr rfl

-- A ledger without a row: the run ends with the row of NULL, not with no row.
example : (query sumCents sumCents_one).check (fun result _ => result = .ok [[.null]])
    (ExecutionContext.initial emptyLedger Env.default) := by
  refine Sql.check_mono (sumCents_check emptyLedger Env.default (position := 0) (index := 1)
    (table := ledgerOf emptyLedger) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    fun _ _ ⟨arranged, perm, result⟩ => ?_
  have none : scanOf emptyLedger 0 (ledgerOf emptyLedger) = [] := by decide +kernel
  rw [none] at perm
  rw [result, List.perm_nil.mp perm]
  decide +kernel

-- The largest integer, then 1, then -1: the order 1, largest integer, -1 overflows, and the
-- order -1, largest integer, 1 does not. The overflow test gives `sometimes`, so neither
-- `sumCents_fails` nor `sumCents_check` applies, and the run stops as unmodeled: it has no
-- value, and its only output is an unmodeled stop.
example : sumOrderTest (centsOf (scanOf cancelLedger 0 (ledgerOf cancelLedger)) 1) =
    some .sometimes := by
  decide +kernel
example : (cancelLedger.run sumCents).value.isNone ∧
    (cancelLedger.run sumCents).outputs.map Output.endsRun = [true] := by
  decide +kernel

-- Eleven texts that read as 999999999999999999: each order overflows, and the run fails.
example : Fails sumCents textLedger :=
  (sumCents_fails textLedger (position := 0) (index := 1) (table := ledgerOf textLedger)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1

/-- For every group and context, {lit}`sql_simp` turns {lit}`count(*)` into the number of rows
and proves that it does not fail. -/
example (context : Resolved.EvalContext) (rows : List (List Value)) :
    Resolved.Aggregate.countRows.eval context rows = .integer rows.length ∧
      Resolved.Aggregate.countRows.fails context rows = false := by
  simp [sql_simp]

/-- The same laws are available to {lit}`grind`, without unfolding the aggregate evaluator. -/
example (context : Resolved.EvalContext) (rows : List (List Value)) :
    Resolved.Aggregate.countRows.eval context rows = .integer rows.length ∧
      Resolved.Aggregate.countRows.fails context rows = false := by
  grind

end SelectSumCases
