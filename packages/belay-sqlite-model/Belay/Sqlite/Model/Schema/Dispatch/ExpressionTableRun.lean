import Belay.Sqlite.Model.Queries.Evaluation.ExpressionLink
import Belay.Sqlite.Model.Schema.Dispatch.NestedRun

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Move one copy of a selected member to the front. An absent choice or an unknown value
keeps the original order. -/
def selectFirst {α : Type} [DecidableEq α] (rows : List α) (pick : Option α) : List α :=
  match pick with
  | none => rows
  | some x => if x ∈ rows then x :: rows.erase x else rows

/-- Every selection gives a permutation of the input. If the member exists, erasing and
prepending it moves one copy. Otherwise the list stays in its original order. -/
theorem selectFirst_perm {α : Type} [DecidableEq α] (rows : List α) (pick : Option α) :
    (selectFirst rows pick).Perm rows := by
  cases pick with
  | none => exact .refl _
  | some x =>
    simp only [selectFirst]
    split
    · exact (List.perm_cons_erase ‹x ∈ rows›).symm
    · exact .refl _

/-- For either polarity and any affinity and collation, permuting the candidates preserves
{name}`inValue`. A permutation preserves emptiness and both existential tests. -/
theorem inValue_perm (a : Option Affinity) (c : Collation) (negated : Bool) (x : Value)
    {xs ys : List Value} (h : xs.Perm ys) :
    inValue a c negated x xs = inValue a c negated x ys := by
  simp only [inValue, h.isEmpty_eq, h.any_eq]

/-- Recover the optional scalar choice. Other readers leave the input in its original order. -/
def ExpressionReader.first? : (k : ExpressionReader) → k.Pick → Option (List Value)
  | .scalar, picked => picked
  | .membership, _ | .existence, _ => none

/-- Run this descriptor on its normalized prefix at the supplied depths, deepest remaining
fuel first. Only the levels this body can reach are needed. -/
def ExpressionBody.run (b : ExpressionBody) (levels : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) (cert : b.tree.Cert) :
    Option NestedResult := do
  let ctx :: rest := levels.drop (levels.length - (b.height + 1)) | none
  (b.tree.run ctx db initial cert (some (cells.getD [])) (some rest)).head?.join

/-- Convert an inner ranking to an expression input. A missing ranking gives a possible
fault. A real failure retains its ending and gives a possible fault to its expression. -/
def expressionInput (r : Option NestedResult) (pick : Option (List Value)) : SubqueryRun :=
  match r with
  | none => { rows := [], fault := .may, ending := .may }
  | some result =>
    { rows := selectFirst result.groups.flatten pick
      fault := if result.hasRanking && result.ending == .done then .none else .may
      ending := result.ending }

/-- Evaluate the explicit choice for a matching key or the sample for a missing key.
Each descendant reads the same statement table through the earlier levels. -/
def ExpressionRoot.read {q : Query} (root : ExpressionRoot q) (table : ExpressionTable root)
    (db : Database) (initial : Option Database) (levels : List EvalContext) (i : Nat)
    (row : List Value) : SubqueryRun := Id.run do
  if let some e := table.find? fun e =>
      let b := root.expansion.bodies[e.body]
      b.index == i && e.cells == b.cells row then
    let b := root.expansion.bodies[e.body]
    return expressionInput (b.run levels db initial e.cells e.inner) (b.reader.first? e.pick)
  if let some b := root.expansion.bodies.find? (·.index == i) then
    return expressionInput (b.run levels db initial (b.cells row) b.tree.sample) none
  return { rows := [], fault := .none }

/-- All contexts from the given fuel down to zero. At each successor, expression bodies
consume one level. The zero context serves empty runs and retains the statement bindings. -/
def ExpressionRoot.levels {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (table : ExpressionTable root) :
    Nat → List EvalContext
  | 0 => [subqueryContext base.clock base.counters base.parameters db root.subs initial 0]
  | n + 1 =>
    let lower := root.levels base db initial table n
    { base with aggregates := [], subqueries := root.read table db initial lower } :: lower

/-- The selected context at the requested depth. The current group's aggregate slots belong
to the caller. Every indexed descent begins with fresh aggregate slots. -/
def ExpressionRoot.withTable {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (table : ExpressionTable root)
    (depth : Nat) : EvalContext :=
  { (root.levels base db initial table depth).headD base with aggregates := base.aggregates }

/-- The occurrence forest of the statement, with the root at the head. -/
abbrev ExpressionRoot.tree {q : Query} (root : ExpressionRoot q) :=
  Occurrences.cons q root.expansion.children .nil

/-- One structural certificate for the statement and one table shared by all expression reads. -/
abbrev ExpressionRoot.Cert {q : Query} (root : ExpressionRoot q) :=
  root.tree.Cert × ExpressionTable root

/-- Use the sample structural choices and the first row at each scalar read. -/
def ExpressionRoot.sample {q : Query} (root : ExpressionRoot q) : root.Cert :=
  (root.tree.sample, [])

/-- Run the statement at the raw statement depth. Each structural child consumes one level.
The root keeps the caller's aggregate slots. Subqueries start a new aggregate scope. -/
def ExpressionRoot.run {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) : Option NestedResult :=
  let levels := root.levels base db initial c.2 root.subs.length
  let ctx := { levels.headD base with aggregates := base.aggregates }
  (root.tree.run ctx db initial c.1 none (some levels.tail)).head?.join

end Belay.Sqlite.Model.Resolved
