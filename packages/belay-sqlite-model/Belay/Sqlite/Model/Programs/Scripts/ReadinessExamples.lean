import Belay.Sqlite.Model.Programs.Scripts.ScriptRunExamples
import Belay.Sqlite.Model.Programs.Scripts.PermittedCheck

set_option doc.verso true

/-! Kernel examples of the readiness check (ADR 0035, D6) and of the output
{lit}`Output.permitted` (D9) in a run. A table {lit}`s(v INTEGER)` gets rows, and a query reads
them:

* {lit}`sum(v)` over the largest integer, 1 and -1 overflows in some orders of the rows and not in
  others, so the run ends with {lit}`Output.unmodeled`;
* {lit}`sum(v)` over the largest integer and 1 overflows in each order, so it fails with error 1;
* the same query with {lit}`LIMIT 0` reads no row and gives the empty result, also over the
  largest integer, 1 and -1, and so does {lit}`group_concat(v)` with {lit}`LIMIT 0` or with
  {lit}`LIMIT ?1` bound to 0;
* {lit}`group_concat(v)` over the rows {lit}`'a'` and {lit}`'b'` gives {lit}`Output.permitted`
  with the sample {lit}`'a,b'`, and the run permits the other order {lit}`'b,a'`;
* the {lit}`sum` query that fails permits no result besides its error. -/

namespace Belay.Sqlite.Model.ReadinessExamples

open Belay.Sqlite.Model Syntax Resolution.Examples ScriptRunExamples

/-- {lit}`CREATE TABLE s(v INTEGER)`. -/
def createS : Syntax.Statement :=
  .createTable (name! "s") [column (name! "v") (some "INTEGER")] []

/-- An INSERT of one row into {lit}`s` for each cell. -/
def insertS (cells : List Syntax.Expr) : Syntax.Statement :=
  .insert (name! "s") none (cells.map ([·])) []

/-- A query of one aggregate of {lit}`v` over {lit}`s`, with an optional LIMIT. -/
def aggregateOf (function : String) (limit : Option Syntax.Expr := none) : Syntax.Statement :=
  .select [.expression (.call function [.identifier (name! "v") .none]) none ""]
    (some { table := name! "s", alias := none }) [] none [] [] limit none

/-- The largest integer, {lit}`9223372036854775807`. -/
def maxInt : Syntax.Expr := .numeric "9223372036854775807"

/-- The integer -1. -/
def minusOne : Syntax.Expr := .negate (.numeric "1")

/-- A text literal. -/
def textLiteral (text : String) : Syntax.Expr := .string text.toUTF8.toList

/-- The overflow of {lit}`sum` depends on the order of the rows, so the run ends with
{lit}`Output.unmodeled`. -/
example : (outputs [createS, insertS [maxInt, .numeric "1", minusOne], aggregateOf "sum"] ==
    [.done 0, .done 3, .unmodeled unmodeledHere]) = true := by
  decide +kernel

/-- Each order of the rows overflows, so the query fails with error 1 ({lit}`SQLITE_ERROR`). -/
example : (outputs [createS, insertS [maxInt, .numeric "1"], aggregateOf "sum"] ==
    [.done 0, .done 2, .error 1]) = true := by
  decide +kernel

/-- With {lit}`LIMIT 0` the query reads no row and gives the empty result. -/
example : (outputs [createS, insertS [maxInt, .numeric "1"],
    aggregateOf "sum" (some (.numeric "0"))] == [.done 0, .done 2, Output.bag []]) = true := by
  decide +kernel

/-- {lit}`LIMIT 0` gives the empty result over the largest integer, 1 and -1, although without
the window the same query overflows in some orders of the rows and the run ends with
{name}`Output.unmodeled`: a window that keeps no row makes the block listable
({name}`Resolved.Query.listableOn`). -/
example : (outputs [createS, insertS [maxInt, .numeric "1", minusOne],
    aggregateOf "sum" (some (.numeric "0"))] == [.done 0, .done 3, Output.bag []]) = true := by
  decide +kernel

/-- The statements before the {lit}`group_concat` query: the table and the rows {lit}`'a'` and
{lit}`'b'`. -/
def lettersScript : List Syntax.Statement :=
  [createS, insertS [textLiteral "a", textLiteral "b"]]

/-- The context of the run of {name}`outputs`. -/
def runContext : ResolveContext := { profile := defaults, mode := .execution }

/-- The connection after the statements of {name}`lettersScript`. -/
def lettersConnection : Connection :=
  (runScriptFrom runContext none 0 { state := { database := {} } }
    (bindValues lettersScript [])).connection

/-- The resolution of the {lit}`group_concat` query on {name}`lettersConnection`. -/
def concatResolution : Except NodeRestriction (Resolved.Statement × ResolveState) :=
  resolveStatement runContext lettersConnection.resolveState (aggregateOf "group_concat")

/-- The query of {name}`concatResolution`, or the query without sources when the resolution
gives no query. -/
def concatQuery : Resolved.Query :=
  match concatResolution with
  | .ok (.query query _, _) => query
  | _ =>
    { sources := [], filter := none, aggregate := false, groupBy := [], columns := [],
      names := [], orderBy := [], offset := 0, limit := none }

/-- The state after {name}`concatResolution`, or the state before it on an error. -/
def concatAfter : ResolveState :=
  match concatResolution with
  | .ok (_, after) => after
  | .error _ => lettersConnection.resolveState

/-- Whether a resolution gives a query without subqueries. -/
def isPlainQuery : Except NodeRestriction (Resolved.Statement × ResolveState) → Bool
  | .ok (.query _ [], _) => true
  | _ => false

/-- The {lit}`group_concat` query resolves to {name}`concatQuery` without subqueries. Proof
sketch: the kernel shows {name}`isPlainQuery`, and each other form of the resolution
contradicts it. -/
theorem concatResolution_eq :
    resolveStatement runContext lettersConnection.resolveState (aggregateOf "group_concat") =
      .ok (.query concatQuery [], concatAfter) := by
  have shape : isPlainQuery concatResolution = true := by decide +kernel
  change concatResolution = _
  unfold concatQuery concatAfter
  revert shape
  cases concatResolution with
  | error => simp [isPlainQuery]
  | ok pair =>
    obtain ⟨statement, after⟩ := pair
    cases statement <;> simp [isPlainQuery]
    rename_i subqueries
    cases subqueries <;> simp

/-- The output of the query is {lit}`Output.permitted` with the sample {lit}`'a,b'`. -/
example : (outputs (lettersScript ++ [aggregateOf "group_concat"]) ==
    [.done 0, .done 2, .permitted [Bags.Bag.ofList [[textValue "a,b"]]]]) = true := by
  decide +kernel

/-- The run also permits the other order {lit}`'b,a'`: a certificate that reads {lit}`'b'` first
passes the Level 1 check ({name}`runScriptPermits_of_check`). -/
theorem concat_permits_reversed :
    runScriptPermits runContext none 2 lettersConnection (aggregateOf "group_concat") []
      (Bags.Ranked.canon [Bags.Bag.ofList [[textValue "b,a"]]]) := by
  let root : Resolved.LinkedRoot concatQuery := ⟨[], .nil, by decide +kernel, by decide +kernel⟩
  let block : Resolved.BlockCertificate := { groups := [([[textValue "a"], [textValue "b"]],
    { columns := [(0, { rows := some [[textValue "b"], [textValue "a"]] })] })] }
  let cert : root.tree.Cert := ((block, Resolved.CompoundChoices.sample _), (), ())
  exact runScriptPermits_of_check (subqueries := []) (after := concatAfter) (value := 0)
    root (certificate := cert) (by decide +kernel) concatResolution_eq (by decide +kernel)
    rfl (by decide +kernel)

/-- {lit}`group_concat(v) … LIMIT 0` over the rows {lit}`'a'` and {lit}`'b'`, which SQLite may
read in each order, gives the empty result. -/
example : (outputs (lettersScript ++ [aggregateOf "group_concat" (some (.numeric "0"))]) ==
    [.done 0, .done 2, Output.bag []]) = true := by
  decide +kernel

/-- {lit}`LIMIT ?1` with the value 0 bound to the parameter gives the empty result, as the literal
{lit}`LIMIT 0` does. -/
example : (outputs (lettersScript ++ [aggregateOf "group_concat" (some (.parameter 1))])
    [[], [], [.integer 0]] == [.done 0, .done 2, Output.bag []]) = true := by
  decide +kernel

/-- The connection after the table and the rows of the largest integer and 1. -/
def overflowConnection : Connection :=
  (runScriptFrom runContext none 0 { state := { database := {} } }
    (bindValues [createS, insertS [maxInt, .numeric "1"]] [])).connection

/-- A step whose output is not {lit}`Output.permitted` permits no other result: the {lit}`sum`
query that fails with error 1 permits no result, also not the one that SQLite would give
without the overflow ({name}`not_runScriptPermits_of_listed`). -/
theorem overflow_permits_nothing (result : Bags.Ranked (List Value)) :
    ¬ runScriptPermits runContext none 2 overflowConnection (aggregateOf "sum") [] result :=
  not_runScriptPermits_of_listed (by decide +kernel)

end Belay.Sqlite.Model.ReadinessExamples
