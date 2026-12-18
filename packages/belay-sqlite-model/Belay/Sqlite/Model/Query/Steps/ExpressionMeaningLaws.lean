module

public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink

public section

set_option doc.verso true

/-! The rankings that a query and the expressions in its nested bodies permit. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- At the body's height, read its clause relation on its enclosing cells. Missing levels
permit no ranking. For an independent body use {lean}`none (α := List Value)` for the cells. -/
def ExpressionBody.meaning (b : ExpressionBody) (levels : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) : ND (Ranked (List Value)) :=
  match levels.drop (levels.length - (b.height + 1)) with
  | [] => fun _ => False
  | ctx :: rest => fun rank => b.height < levels.length ∧
      ∃ m ∈ b.tree.meanings ctx db initial (some (cells.getD [])) (some rest), m rank

/-- Every input at this level answers its descriptor on the normalized enclosing cells.
An unknown index has an empty input. A descriptor above the available depth gets a
softened input. Otherwise the input has no fault, ends with {name}`RunEnd.done`, and
supplies rows that arrange a ranking permitted by its clauses.
Rows with the same key get the same answer, including all rows for an independent body. -/
def ExpressionRoot.PermittedReads {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (lower : List EvalContext)
    (f : Nat → List Value → SubqueryRun) : Prop :=
  (∀ i, (∀ b ∈ p.expansion.bodies, b.index ≠ i) → ∀ row,
    f i row = { rows := [], fault := .none }) ∧
  ∀ b ∈ p.expansion.bodies, ∀ row,
    (∀ other, b.cells row = b.cells other → f b.index row = f b.index other) ∧
    if b.height ≥ lower.length then f b.index row = expressionInput none none
    else ∃ rank rows, b.meaning lower db initial (b.cells row) rank ∧ rank.arrange rows ∧
      f b.index row = { rows, fault := .none, ending := .done }

/-- At depth zero the only stack contains the empty statement lookup. At each successor
depth the lower stack is permitted and the new context uses its permitted expression reads.
Each inner context starts with an empty aggregate scope. For every descriptor that already
fits at the preceding depth, the new context and the head of the lower stack give the same
answer on every row. At depth one this condition requires nothing. -/
def ExpressionRoot.PermittedLevels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : Nat → List EvalContext → Prop
  | 0, ls => ls = [subqueryContext base.clock base.counters base.parameters db p.subs initial 0]
  | n + 1, ls => ∃ lower f, p.PermittedLevels base db initial n lower ∧
      p.PermittedReads db initial lower f ∧
      (∀ b ∈ p.expansion.bodies, b.height < n → ∀ row,
        f b.index row = (lower.headD base).subqueries b.index row) ∧
      ls = { base with aggregates := [], subqueries := f } :: lower

/-- SQLite may give a ranking when the root clauses permit it in the following context.

* With no descriptors and no inherited aggregates, a root meaning in the caller's context
  permits the ranking with no lower stack.
* Otherwise, there is a stack that satisfies {name}`ExpressionRoot.PermittedLevels` at the
  length of the statement's subquery list. A root meaning permits the ranking in its head
  context with the caller's aggregate slots and the stack tail as lower levels.

The expression inputs come from the inner meanings. An independent body has one answer.
A scalar uses the head row of an arrangement, which belongs to the first nonempty group
when a row exists.
Every descriptor needs an answer even for enclosing cells that no row supplies.
If such cells have no permitted answer at the required depth, no ranking is permitted. -/
def ExpressionRoot.meaning {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : ND (Ranked (List Value)) := fun rank =>
  if p.expansion.bodies.isEmpty && base.aggregates.isEmpty then
    ∃ m ∈ p.tree.meanings base db initial none, m rank
  else ∃ ls, p.PermittedLevels base db initial p.subs.length ls ∧
    ∃ m ∈ p.tree.meanings { ls.headD base with aggregates := base.aggregates }
      db initial none (some ls.tail), m rank

/-- The admissible rankings of a resolved query. A linked root with expression readers or
inherited aggregate slots uses the shared choices of {name}`ExpressionRoot.meaning`.
Otherwise a structural link with the supplied body list must permit the ranking. A missing
structural link in that case gives no rankings. Supply an empty body list for a leaf. -/
def Query.meaning (ctx : EvalContext) (q : Query) (db : Database) (initial : Option Database)
    (subs : List Query) : ND (Ranked (List Value)) :=
  match q.readerRoot? subs ctx with
  | some p => p.meaning ctx db initial
  | none => fun rank => ∃ root : LinkedRoot q, root.subs = subs ∧ root.meaning ctx db initial rank

/-- For every descriptor and all enclosing cells, the table read at its checked height
has no fault. An empty descriptor list imposes no condition on the table. -/
def ExpressionRoot.ReadsSucceed {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) : Prop :=
  ∀ b ∈ p.expansion.bodies, ∀ row,
    (p.read t db initial (p.levels base db initial t b.height) b.index row).fault = .none

/-- Query meaning uses the chosen reader root when available and a linked root otherwise.
Proof sketch: compute the two branches of the root lookup. -/
theorem Query.meaning_eq (ctx : EvalContext) (q : Query) (db : Database) (initial : Option Database)
    (subs : List Query) :
    q.meaning ctx db initial subs =
      match q.readerRoot? subs ctx with
      | some p => p.meaning ctx db initial
      | none => fun rank => ∃ root : LinkedRoot q, root.subs = subs ∧ root.meaning ctx db initial rank := by rfl

end Belay.Sqlite.Model.Resolved
