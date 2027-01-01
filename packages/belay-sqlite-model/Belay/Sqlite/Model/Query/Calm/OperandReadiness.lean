module

public import Belay.Sqlite.Model.Query.RowOrder
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import BelaySqliteDomain.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Certificates.Exec
public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import BelaySqliteDomain.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

/-! Test whether each reached block gives one ranking. -/

namespace Belay.Sqlite.Model
open Bags

/-- Test whether all cuts through a tie group select identical values. If the test
passes, return the tie groups of the sample window. A zero limit returns no groups. -/
def Bags.Ranked.certainWindow {α : Type} [BEq α] (skip : Nat) (keep : Option Nat)
    (gs : List (List α)) : Option (Ranked α) :=
  if Certificates.windowCertain skip keep gs then some ((windowLists skip keep gs).map Bag.ofList)
  else none

namespace Resolved

/-- Test the block on its joined source rows. Each supplied child must have the ranking
used for the join. A skipped source needs no child ranking. -/
def Query.onlyBlockRanking (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceRows) (uses : List (Query × Option NestedResult))
    (children : Unit → Option (List (Ranked (List Value)))) : Option (Ranked (List Value)) :=
  if q.skipsDerived ctx then some [] else do
    let ranks ← children ()
    if uses.mapM (fun u => u.2.map fun r => r.groups.map Bag.ofList) != some ranks then none
    else
      let .ok src ← q.joinOccurrences ctx db initial q.sources uses seed | none
      let bound ← q.bindWindow ctx.parameters
      if bound.listableOn ctx src.rows then
        Ranked.certainWindow bound.offset bound.limit
          (bound.tieGroupRows ctx src.rows)
      else none

/-- Test the representatives in the input-order fold. Return its rows when every
operator has certain representatives. Use the accumulated left rows at each operator. -/
def certainCompoundRows {β : Type} (cols : List Collation) (read : β → List (List Value))
    (terms : List (CompoundOperator × β)) (left : List (List Value)) : Option (List (List Value)) :=
  let (rows, certain) := combinedRows cols read (fun op l r _ => op.keepsCertain cols l r)
    terms (CompoundChoices.sample _) (left, true)
  if certain then some rows else none

/-- Combine fixed operand bags and test the window on the fresh compound records. -/
def Compound.onlyRanking (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ranks : List (Ranked (List Value))) : Option (Ranked (List Value)) := do
  let bound ← q.bindWindow ctx.parameters
  guard (ranks.length == cmp.rest.length + 1)
  let read := fun (i : Nat) => (ranks[i]?.getD []).toBag.sample rowOrder
  let rows ← certainCompoundRows cmp.collations read
    (numberTerms (compoundOperators cmp.rest) 1).val (read 0)
  let records := rows.map (q.compoundRecord ctx outer)
  return Ranked.map Prod.fst (← Ranked.certainWindow bound.offset bound.limit
    (Ranked.rankLists bound.recordOrder records))

/-- Return the fixed ranking of each sibling in order when its block passes the certainty
tests. A bound zero limit skips the derived sources. Otherwise each child must have a fixed
ranking before the parent tests its joined rows or combines its operands. Use an absent
outer row for a root. A supplied stack selects the context at each structural depth.
An exhausted stack supplies empty child rankings. -/
def Occurrences.onlyRankings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → (below : Option (List EvalContext) := none) →
      Option (List (Ranked (List Value)))
  | .nil, _, _ => some []
  | .cons q cs ss, outer, below => do
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let seed : SourceRows := ⟨[cells],cells.length,.none,cells⟩
    let next := below.bind List.head?
    let uses := cs.queries.zip (match below with
      | some [] => cs.queries.map fun _ => some {}
      | _ => cs.run (next.getD ctx) db initial cs.sample (some cells) (below.map List.tail))
    let children := fun _ : Unit => match below with
      | some [] => some (cs.queries.map fun _ => [])
      | _ => cs.onlyRankings (next.getD ctx) db initial (some cells) (below.map List.tail)
    let head ← match q.compound with
      | some cmp => do cmp.onlyRanking ctx q cells (← children ())
      | none => q.onlyBlockRanking ctx db initial seed uses children
    return head :: (← ss.onlyRankings ctx db initial outer below)

/-- Return the unique ranking established by the block tests. For example, an outer zero
limit forgets a child's uncertain cut. For a single-state query, use an absent initial
database. -/
def LinkedRoot.onlyRanking {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) : Option (Ranked (List Value)) := do
  let [r] ← root.tree.onlyRankings ctx db initial none | none
  return r


/-- Test the availability of the input rows and the window of a flat block. Success
of this test supplies a ranking even when the block has a definite error. -/
def Query.flatInputs (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (outer : Option (List Value)) : Bool :=
  let cells := outer.elim [] fun row =>
    row.take q.outer ++ List.replicate (q.outer - row.length) .null
  let seed : SourceRows :=
    { rows := [cells], width := cells.length, outer := cells, fault := .none }
  q.compound.isNone && (q.bindWindow ctx.parameters).isSome &&
    (q.joinOccurrences ctx db initial q.sources [] seed).any (·.isOk)

/-- Check each operand for a ranking on valid choices. A successful child summary
supplies a ranking even for a nested operand. A flat block can also supply one on error.
Use the endings in written order. -/
def Occurrences.knownRanks (ctx : EvalContext) (db : Database) (initial : Option Database)
    (outer : Option (List Value)) : Occurrences → List (Option RunEnd) → Bool
  | .nil, [] => true
  | .cons q cs ss, e :: tail =>
    let flat := match cs with | .nil => q.flatInputs ctx db initial outer | .cons .. => false
    (e == some .done || flat) && ss.knownRanks ctx db initial outer tail
  | _, _ => false

/-- The selected list of rows of the first sibling when its listing succeeds. -/
def Occurrences.firstRows (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Option (List (List Value))
  | .nil, _ => none
  | .cons q cs _, outer => do
    let [r] ← (Occurrences.cons q cs .nil).onlyRankings ctx db initial outer | none
    return r.toBag.sample rowOrder

/-- The ending of a two-term compound on the supplied left rows and operand endings.
The window and the operator determine when a count or an ending is read. Use the same
SQLite demand calculation as the full compound run. -/
def _root_.Belay.Sqlite.Model.CompoundOperator.twoEnd (ctx : EvalContext) (q : Query)
    (op : CompoundOperator)
    (left : List (List Value)) (le re : RunEnd) : RunEnd :=
  let cmp : Compound := { first := 0, rest := [(op,1)], collations := [] }
  let read := fun (i : Nat) (_ : List Value) =>
    { rows := if i == 0 then left else [], ending := if i == 0 then le else re,
      fault := .none : SubqueryRun }
  cmp.ending { ctx with subqueries := read } q []

/-- A refused child can have any ending. A definite child has only its reported ending.
These six alternatives describe endings only. They do not enumerate certificates. -/
def RunEnd.alternatives (ending : RunEnd) : List RunEnd :=
  if ending == .may then [.done, .may, .function, .overflow false, .overflow true, .mismatch]
  else [ending]

/-- Decide the ending for two operands when both rankings are available. Supply the left row count
except for UNION. For a refused operand, check that every possible ending gives
the same compound ending. This includes a right operand skipped by a full direct window. -/
def Compound.pairEnding (q : Query) (ctx : EvalContext) (cmp : Compound)
    (operands : List (Option RunEnd)) (left : Option (List (List Value))) : Option RunEnd := do
  let [(op, _)] := cmp.rest | none
  let [some le, some re] := operands | none
  let input := if op == .union then some [] else left
  let rows ← input
  let run := CompoundOperator.twoEnd ctx q op rows
  let answer := run le re
  if le.alternatives.all (fun l => re.alternatives.all (fun r => run l r == answer))
    then some answer else some .may

/-- Determine direct-chain demand in written order. A full window skips all later
operands. A successful operand needs its size only when another operand follows. -/
def directSummary (read : Nat → Option RunEnd × Option Nat) (count : WindowCount) :
    List Nat → Option RunEnd
  | [] => some .done
  | i :: tail =>
    if count.limit == some 0 then some .done else do
      let e ← (read i).1
      match e.direct count with
      | .done =>
        if tail.isEmpty then some .done else do
          let n ← (read i).2
          directSummary read (count.after n) tail
      | .mismatch => some .mismatch
      | .function => some .function
      | .overflow grouped => some (.overflow grouped)
      | .may => some .may

/-- If all operators are UNION ALL, a bound window counts the operands in written
order. Unknown row counts are needed only at reached successful nonfinal operands. -/
def Compound.directEnding (ctx : EvalContext) (q : Query) (cmp : Compound)
    (ends : List (Option RunEnd)) (sizes : Nat → Option Nat) : Option RunEnd := do
  let bound ← q.bindWindow ctx.parameters
  let steps := (numberTerms (compoundOperators cmp.rest) 1).val
  guard ((q.orderBy.isEmpty && steps.all (fun step => step.1 == .unionAll)) &&
    ends.length == cmp.rest.length + 1)
  directSummary (fun i => ((ends[i]?).join, sizes i))
    {offset := bound.offset, limit := bound.limit} (0 :: steps.map Prod.snd)

/-- Return the fixed rows at one sibling index. An absent index or uncertain bag gives no rows. -/
def Occurrences.rowsAt (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → Nat → Option (List (List Value))
  | .nil, _, _ => none
  | t@(.cons _ _ _), outer, 0 => t.firstRows ctx db initial outer
  | .cons _ _ ss, outer, i + 1 => ss.rowsAt ctx db initial outer i

end Resolved

end Belay.Sqlite.Model
