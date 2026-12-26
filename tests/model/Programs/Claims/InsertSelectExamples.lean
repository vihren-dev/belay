import Belay.Sqlite.Model.Exec
import Belay.Sqlite.Model
import Programs.Clock.ScriptRunExamples
import Schema.Writes.InsertSelectExamples

set_option doc.verso true

/-! Examples of the executions of INSERT from a query (ADR 0019, D4, amended 2026-10-25), checked by
{lit}`#guard` when the package builds. The statement has one execution for each order in which
SQLite may read its source table. The examples check these facts:

* A source table with a {lit}`UNIQUE` column can be read by its scan or by the index, so INSERT
  from it has two executions that assign other rowids to the rows. A source without an index has one.
* A source error after rows that all succeed ends the statement and keeps no row, also when
  SQLite collects the rows first. The two cases differ in {lit}`last_insert_rowid()`.
* A conflict of an earlier row ends the statement before a later source error.
* A statement that reads its target is a statement with its own run.
* With {lit}`LIMIT`, the scan stops before a row that the index reads first, so one execution succeeds
  and the other fails with the same statement.
* The copy of a source under the rowids of the source is in {lit}`InsertSelectTransferExamples`. -/

namespace Belay.Sqlite.Model.InsertSelectExamples

open Belay.Sqlite.Model Syntax

/-- A new connection with an empty database. -/
def start : Connection := { state := { database := {}, counters := Counters.newConnection } }

/-- The runs of all complete executions of the statements, from the empty database, where
statement {lit}`i` reads the values of item {lit}`i` of {lit}`values`. -/
def runs (script : List Syntax.Statement) (values : List (List Value) := []) : List ScriptRun :=
  runScriptAllFrom context none 0 start (bindValues script values)

/-- The output lists of all complete executions. -/
def allOutputs (script : List Syntax.Statement) (values : List (List Value) := []) : List (List Output) :=
  (runs script values).map (·.outputs)

/-- The rows of the table at the position, in scan order, after each complete execution. -/
def tables (position : Nat) (script : List Syntax.Statement) (values : List (List Value) := []) :
    List (Option (List (List Value))) :=
  (runs script values).map fun run => (run.connection.state.database.table position).map fun table =>
    table.scanRows.map (·.values)

-- With an index on x, the statement has two executions: the scan assigns the rowids 1 and 2 to 20 and
-- 10, as the model's own run does, and the index order assigns them to 10 and 20, as native 3.51.0 does
-- for this statement. Both end with the change count 2.
#guard tables 2 indexedCopy (twoRows 3) ==
  [some [[.integer 1, .integer 20], [.integer 2, .integer 10]],
    some [[.integer 1, .integer 10], [.integer 2, .integer 20]]]
#guard (allOutputs indexedCopy (twoRows 3)).map (·.getLast?) == [some (.done 2), some (.done 2)]

-- The first execution is the model's own run.
#guard (runs indexedCopy (twoRows 3)).head?.map (·.outputs) ==
  some (runScriptFrom context none 0 start (bindValues indexedCopy (twoRows 3))).outputs

-- Without an index there is one order, and so one execution.
#guard tables 1 plainCopy (twoRows 2) == [some [[.integer 1, .integer 20], [.integer 2, .integer 10]]]

-- The query fails after a row that was inserted into another table: the statement rolls back, so the
-- target has no row, and last_insert_rowid() is the rowid of the last row that the statement wrote.
#guard allOutputs (overflowScript "t" [createIdTarget]) (overflowValues 2) ==
  [[.done 0, .done 0, .done 1, .done 1, .error 1, Output.bag [[.integer 5]]]]

-- A query that reads the written table is collected before the first write, so the failure comes before
-- any write and last_insert_rowid() stays at the rowid of the last row of the source.
#guard allOutputs (overflowScript "s" []) (overflowValues 1) ==
  [[.done 0, .done 1, .done 1, .error 1, Output.bag [[.integer 2]]]]

-- A conflict of an earlier row ends the statement before the failure of a later source row: the
-- error is the constraint error 19, not the overflow.
#guard (allOutputs (plainSource ++ [createIdTarget, insertFive, insertParameter, insertParameter, insertAbs "t" "s"])
    (overflowValues 3)).map (·.getLast?) == [some (.error 19)]

-- INSERT of the rows of a table into the table does not grow without end: it doubles the rows once.
#guard (allOutputs (plainSource ++ [insertParameter, insertParameter, insertAbs "s" "s"])
    [[], [.integer 1], [.integer 2]]).map (·.getLast?) == [some (.done 2)]

-- A statement with a trigger is described for one order of its source only. A source with two orders
-- (a scan and an index) is not described: the statement ends the run as a statement that the model does
-- not run. With one order the trigger runs as for VALUES rows and the change count is the rows of the
-- statement.
#guard (allOutputs (triggeredCopy indexedSource) (twoRows 5)).map (·.getLast?.map Output.endsRun) == [some true]
#guard (allOutputs (triggeredCopy plainSource) (twoRows 4)).map (·.getLast?) == [some (.done 2)]

-- The scan reaches the row 5 and stops at the limit. The index reaches the smallest integer first, and
-- abs of it is an integer overflow, so that execution is an error and the target stays empty (native
-- 3.51.0 gives both results). Each execution has its own later query.
#guard (allOutputs limitedCopy (overflowValues 3)).map (·.drop 5) ==
  [[.done 1, Output.bag [[.integer 5]]], [.error 1, .rows []]]

open Resolution.Examples

/-- Two rows tie on k. The descending index lets SQLite read 20 first.
The window selects one value and the final query observes that same value. -/
def tiedCopy (indexed : Bool) (offset : String) : List Syntax.Statement :=
  let x := name! "x"
  let k := name! "k"
  let src := name! "src"
  let dst := name! "dst"
  let index := Syntax.Statement.createIndex (name! "idx_kx_desc") false src
    [key k, { key x with descending := true }] none
  let col := column x (some "INT")
  let projection := [ResultColumn.expression (.identifier x .none) none "x"]
  [.createTable src [col, column k (some "INT")] []] ++
    (if indexed then [index] else []) ++
    [.createTable dst [col] [],
     .insert src none [[.numeric "10", .numeric "0"], [.numeric "20", .numeric "0"]] [],
     .insertSelect dst none
       { columns := projection, source := some { table := src, alias := none }, joins := [],
         filter := none, groupBy := [], orderBy := [key k], limit := some (.numeric "1"),
         offset := some (.numeric offset) } [],
     .select projection (some { table := dst, alias := none }) [] none [] [] none none]

/-- Exactly the final reads of the two allowed writes, in either enumeration order.
Checking the whole list excludes any additional output. -/
def tiedReads (indexed : Bool) (offset : String) : Bool :=
  ((allOutputs (tiedCopy indexed offset)).map List.getLast?).isPerm
    [some (Output.bag [[.integer 10]]), some (Output.bag [[.integer 20]])]

set_option maxRecDepth 8192 in
example : tiedReads true "0" = true := by decide +kernel
#guard tiedReads false "0"
#guard tiedReads true "1"
#guard (allOutputs (tiedCopy true "2")).map List.getLast? == [some (.rows [])]

/-- A fixed projection with a hidden sort key and a bound window. -/
def tiedWindow (offset : Nat) (limit : Option Nat) : Resolved.Query :=
  { Resolved.Query.oneTable 0 0 none [.column 0] ["x"] with
    orderBy := [{ key := .expression (.column 1) }], offset, limit }

/-- Compare each small window with first permuting the complete ties,
including duplicates, then slicing. -/
def matchesPermutations (input : List (List Value)) : Bool :=
  (List.range (input.length + 2)).all fun offset =>
    (none :: (List.range (input.length + 2)).map some).all fun limit =>
      let q := tiedWindow offset limit
      let orders := Resolved.groupOrders (q.tieGroupRows (.plain 0) input)
      let expected := (orders.map (Bags.slice offset limit)).eraseDups
      (q.visibleOrders (.plain 0) input).isPerm expected

#guard matchesPermutations []
#guard matchesPermutations [[.integer 1, .integer 0], [.integer 2, .integer 0],
  [.integer 1, .integer 0], [.integer 4, .integer 1], [.integer 3, .integer 1]]

-- Enumerating the full tie instead of the visible window would require 32! orders.
/-- Number of enumerated orders when a window cuts a tie of 32 distinct rows.
The full window exceeds the listing budget. -/
def largeTie (offset : Nat) (limit : Option Nat) : Option Nat :=
  let rows := (List.range 32).map fun i => [Value.integer (Int.ofNat i), .integer 0]
  ((tiedWindow offset limit).windowProductions (.plain 0)
    { rows, width := 2, fault := .none } true).map List.length

#guard largeTie 15 (some 1) == some 32
#guard largeTie 0 none == none

/-- Check {name}`Resolved.Query.validateWindow` on one full order even where enumerating all orders
would exceed the budget. Reject missing occurrences and a forged key. -/
def validateLargeTie : Bool :=
  let rows := (List.range 32).map fun i => [Value.integer (Int.ofNat i), .integer 0]
  let q := tiedWindow 0 none
  let records := (q.uniqueRecords (.plain 0) rows).reverse
  let validate := q.validateWindow (.plain 0) rows
  validate records == some (records.map Prod.fst) &&
    (validate records.tail).isNone &&
    (validate (([.integer 31], [.integer 1]) :: records.tail)).isNone

#guard validateLargeTie

/-- A failing first row can move past LIMIT in another order. The sample
alone cannot certify a complete listing of executions. -/
def overflowWindow : Resolved.Query :=
  { Resolved.Query.oneTable 0 0 none [.scalar .abs (.cons (.column 0) .nil)] ["x"] with
    limit := some 1 }

#guard (overflowWindow.windowProductions (.plain 0)
  { rows := [[.integer (-9223372036854775808)], [.integer 1]], width := 1,
    fault := .none } true).isNone

/-- Check {name}`partialExecutions` and {name}`runScriptStep` on an incomplete INSERT SELECT.
Scanning the maximum integer before NULL needs random rowid allocation.
Use both index directions so either access path can be the one that reads
NULL first and writes rowids 1 and the maximum. -/
def mixedCopy (maximumFirst : Bool) : Bool :=
  let maxId := Value.integer 9223372036854775807
  let values := if maximumFirst then [[maxId], [.null]] else [[.null], [maxId]]
  let source := indexedSource.map fun stmt => match stmt with
    | .createIndex name unique table keys filter =>
      .createIndex name unique table (keys.map fun key => { key with descending := !maximumFirst }) filter
    | other => other
  let setup := source ++ [createIdTarget, insertParameter, insertParameter]
  let c := (runScriptFrom context none 0 start (bindValues setup ([[], [], []] ++ values))).connection
  let copy := Syntax.Statement.insertSelect (name! "t") (some [name! "id"])
    { columns := [.expression (.identifier (name! "x") .none) none "x"],
      source := some { table := name! "s", alias := none }, joins := [], filter := none,
      groupBy := [], orderBy := [], limit := none, offset := none } []
  let step := runScriptStep context none 5 c copy []
  let known := partialExecutions context none 5 c copy []
  let outputs := known.map fun execution =>
    (execution.output, (execution.next.state.database.table 2).map fun t => t.scanRows.map Row.values)
  match step with
  | .ended _ => outputs == [(.done 2, some [[.integer 1], [maxId]])]
  | .continued .. => false

#guard mixedCopy true
#guard mixedCopy false

end Belay.Sqlite.Model.InsertSelectExamples
