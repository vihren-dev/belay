import Belay.Sqlite.Model.Schema.Dispatch.NestedReadiness

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- Check the set operators on the sample at this occurrence. An unordered window on a
set operation must select the same visible rows at either cut. -/
private def Compound.admits (ctx : EvalContext) (q : Query) (cmp : Compound)
    (operands : List (Option NestedResult)) : Bool := Id.run do
  let read := fun (i : Nat) => ((operands[i]?).join.map (·.groups.flatten)).getD []
  let terms := (numberTerms (compoundOperators cmp.rest) 1).val
  let some rows := certainCompoundRows cmp.collations read terms (read 0) | return false
  let some bound := q.bindWindow ctx.parameters | return true
  return !q.orderBy.isEmpty || cmp.rest.all (·.1 == .unionAll) ||
    Certificates.windowCertain bound.offset bound.limit [rows]

/-- Test the sample inputs at each occurrence. A parent aggregate or window can read the
order of a DISTINCT child. A set operation checks the spelling of each representative.
Use no enclosing row at the root. -/
def Occurrences.admits (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Bool → Bool
  | .nil, _, _ => true
  | .cons q cs ss, outer, readsOrder =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let inputs := cs.run ctx db initial cs.sample (some cells)
    let localTest := match q.compound with
      | some cmp => cmp.admits ctx q inputs
      | none =>
        !readsOrder || q.distinct.isNone ||
          match q.joinOccurrences ctx db initial q.sources (cs.queries.zip inputs)
              { rows := [cells], width := cells.length, outer := cells, fault := .none } with
          | some (.ok src) => (q.bindWindow ctx.parameters).all
              (fun bound => bound.distinctRecordsCertain ctx src.rows)
          | _ => false
    localTest && cs.admits ctx db initial (some cells)
      (readsOrder || q.aggregate || (q.bindWindow ctx.parameters).any
        (fun b => b.limit.isSome || b.offset != 0)) && ss.admits ctx db initial outer readsOrder

/-- The extra answer for a linked SELECT. A refusal overrides the present run. A definite
error or result applies when the present evaluator has no answer. A successful result
keeps the sample rows for prediction and the optional single ranking for the public output. -/
inductive NestedAnswer where
  /-- A choice can affect the ending. -/
  | refused
  /-- The sum exceeds the integer range. -/
  | overflow
  /-- The window value is not an integer. -/
  | mismatch
  /-- A scalar function fails. -/
  | function
  /-- The sample succeeded. An absent ranking calls for a permitted output. -/
  | rows (sample : NestedResult) (listed : Option (Ranked (List Value)))

/-- The block evaluator already handles a SELECT without linked sources or DISTINCT
when its subqueries pass the fallible-call check. An empty subquery list always uses
the block evaluator. -/
def Query.usesBlock (q : Query) (subs : List Query) : Bool :=
  subs.isEmpty || (q.childIndices.isEmpty && (q.distinct.isNone || q.sources.isEmpty) &&
    subqueriesPlain (q.nestedSubqueries subs))

/-- Classify a SELECT for dispatch. A missing answer uses the existing evaluator.
A query with an expression subquery cannot link. A present modeled answer has priority
over a definite linked answer. Use no initial database for a single-state query. -/
def Query.nestedAnswer (q : Query) (subs : List Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (present : Option (SourceRows × QueryRun)) : Option NestedAnswer :=
      do
  guard (!(q.usesBlock subs))
  let root ← q.link? subs
  let ending ← root.readiness ctx db initial
  if ending == .may then return .refused
  guard (!(present.isSome && q.readyWith subs ctx present))
  guard (root.tree.admits ctx db initial none false)
  match ending with
  | .done =>
    let sample ← root.run ctx db initial root.tree.sample
    return .rows sample (root.onlyRanking ctx db initial)
  | .mismatch => return .mismatch
  | .overflow _ => return .overflow
  | .function => return .function
  | .may => return .refused

/-- Whether dispatch has a modeled statement run. An absent linked answer uses
the block readiness test. Use no initial database for a single-state observation. -/
def Query.described (q : Query) (clock : Int) (counts : Counters) (params : List Value)
    (db : Database) (subs : List Query) (initial : Option Database := none) : Bool :=
  let ctx := statementContext clock counts params db subs initial
  let ran := q.runOn clock counts params db subs initial
  match q.nestedAnswer subs ctx db initial ran with
  | some .refused => false
  | some .overflow | some .mismatch | some .function | some (.rows ..) => true
  | none => q.readyWith subs ctx ran

end Belay.Sqlite.Model.Resolved
