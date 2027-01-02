import BelaySqlite.ReadBlock

set_option doc.verso true

/-! A prepared SELECT interpreter. A private choice fixes one realized
inner window before an enclosing reader observes it. Errors, refusal and
an empty successful result are different exits. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved BelayFoundations.Exec

/-- Decide reached failures before asking for output rows. A traversal
that can change success into failure remains outside this profile. -/
def check (ctx : EvalContext) (q : Query) (source : SourceRows) (run : QueryRun) :
    Option (Option RuntimeError) :=
  if source.fault != .none || run.fault == .may then none
  else if run.mismatch then some (some .datatypeMismatch)
  else match q.overflowOn ctx source.rows with
    | none => none
    | some true => some (some .integerOverflow)
    | some false => some (if run.fault == .must then some .functionError else none)

/-- Read a block with its window already bound. A compound with certain
operators reads its term outputs from the same context as the fault test. -/
def produce (key : Decision) (ctx : EvalContext) (q : Query) (rows : GroupRows) :
    Program Ops GroupRows :=
  match q.compound with
  | none => block key ctx q rows
  | some c => emit key q (q.compoundRecords ctx c (rows.headD [])) true

/-- Replace a single resolved occurrence. The callback receives the
enclosing cells, so a correlated use retains its own row environment. -/
def install (ctx : EvalContext) (index : Nat) (run : List Value → SubqueryRun) : EvalContext :=
  { ctx with subqueries := fun i row => if i == index then run row else ctx.subqueries i row }

/-- A compound term reports its ending only when its parent reaches it.
The default aggregate traversal alone cannot decide overflow. Carry a
possible fault to the demanding reader when the orders disagree. -/
def lookupChild (ctx : EvalContext) (db : Database) (q : Query) (outer : List Value) :
    SubqueryRun :=
  let found := q.subqueryRun ctx db outer
  -- A failed operand has no rows to contribute. In particular a skipped
  -- suffix must not enter the parent tie and displace a delivered row.
  let run := match found.ending with
    | .done => found
    | .may | .function | .overflow _ | .mismatch => { found with rows := [] }
  if q.compound.isSome || q.sumFree then run else
  match q.sourceAfter ctx outer db with
  | none => run
  | some source =>
    if (q.overflowOn ctx source.rows).isNone then { run with rows := [], fault := .may, ending := .may }
    else run

/-- Retain a deferred lookup for correlated queries and unbounded scalar
readers. For a closed window, bind a successful result once and let all
readers of that occurrence observe it. Keep failures latent, including
those hidden by a short circuit in the enclosing expression. -/
def child (key : Decision) (db : Database) (ctx : EvalContext) (i : Nat) (q : Query) :
    Program Ops EvalContext :=
  let lookup := lookupChild ctx db q
  let deferred := install ctx i lookup
  if q.outer != 0 then .ret deferred else
  match q.source ctx db, q.bindWindow ctx.parameters with
  | some source, some bound =>
    if bound.limit.isNone && bound.offset == 0 then .ret deferred else
    if check ctx q source (q.run ctx source.rows) == some none then
      (produce key ctx bound source.rows).bind fun rows =>
        .ret (install ctx i (fun _ => { rows, fault := .none }))
    else .ret deferred
  | none, _ | some _, none => .ret deferred

/-- The resolver places children later in the statement's query vector.
Install them first. Occurrence zero is reserved for the outer query. -/
def context (key : Decision) (db : Database) (base : EvalContext) :
    Nat → List Query → Program Ops EvalContext
  | _, [] => .ret base
  | i, q :: rest =>
    (context key db base (i + 1) rest).bind fun ctx =>
      child { key with occurrence := i + 1 } db ctx i q

/-- Execute on one resolved environment. In particular LIMIT bindings
are read anew on every execution and OFFSET is ignored for LIMIT zero. -/
def query (key : Decision) (db : Database) (ctx : EvalContext) (q : Query)
    (subs : List Query) : Program Ops Effect :=
  match q.source ctx db with
  | none => .gap s!"Statement {key.statement} has no supported input. Simplify the FROM clause."
  | some source =>
    let run := q.run ctx source.rows
    if !subqueriesPlain (q.nestedSubqueries subs) ||
        (!q.coveredWith subs && q.refusesDistinct ctx source.rows run) then
      .gap s!"Statement {key.statement} has an unsupported query. Simplify its subqueries or DISTINCT."
    else match check ctx q source run with
      | none => .gap s!"Statement {key.statement} depends on scan order. Avoid order-sensitive expressions."
      | some (some reason) => .ret (.error reason db)
      | some none => match q.bindWindow ctx.parameters with
        | none => .ret (.error .datatypeMismatch db)
        | some bound =>
          (produce key ctx bound source.rows).bind fun rows => .ret (.rows rows db)

/-- Install with {name}`BelaySqlite.step` to execute SELECTs alongside
the built-in controls. The frame comes from checked preparation. This
interface has one session and reserves invocation zero for the statement. -/
def evaluate : Evaluate := fun f =>
  match f.handle.bound with
  | .query q subs =>
    let key : Decision := ⟨0, f.index, 0, 0, 0, 0⟩
    let db := f.connection.database
    let base := { EvalContext.plain f.now with
      parameters := f.values
      counters := f.connection.counters.view f.handle.bound.counterReads }
    (context key db base 0 subs).bind fun ctx => query key db ctx q subs
  | .begin | .commit | .rollback | .setting .. | .prepareError ..
  | .createTable .. | .createView .. | .createIndex .. | .createTrigger ..
  | .addColumn .. | .drop .. | .rewrite .. | .dropColumn ..
  | .insert .. | .update .. | .upsert .. | .insertSelect .. | .delete .. => unsupported f

end BelaySqlite.Read
