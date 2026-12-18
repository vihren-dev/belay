module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.ExpressionRuns
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExtremumLaws
public import Belay.Sqlite.Model.Query.Steps.GroupLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.ChoiceLaws
import Belay.Sqlite.Model.Expressions.StructureLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExpressionRuns
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExtremumLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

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

/-! A group uses the reads on its member rows and on the empty row. -/

/-- Two contexts agree on a row if their statement bindings and aggregate slots agree
and each index supplies the same run on this row. Other rows impose no condition. -/
def EvalContext.AgreesAt (a b : EvalContext) (row : List Value) : Prop :=
  a.clock = b.clock ∧ a.parameters = b.parameters ∧ a.counters = b.counters ∧
  a.aggregates = b.aggregates ∧ ∀ i, a.subqueries i row = b.subqueries i row

/-- Every expression gives the same value and JSON tag on a row on which its contexts
agree. The primitive reads required by {name}`Expr.evaluate_congr` all agree there. -/
theorem EvalContext.AgreesAt.eval {a b : EvalContext} {row : List Value}
    (h : a.AgreesAt b row) (e : Expr) :
    e.eval a row = e.eval b row ∧ e.givesJson a row = e.givesJson b row := by
  exact Expr.eval_of_same_reads h e

/-- Giving both contexts the same values for the aggregate calls preserves agreement on
each row. The slots depend only on those values and the query. -/
theorem EvalContext.AgreesAt.readers {a b : EvalContext} {row : List Value}
    (h : a.AgreesAt b row) (q : Query) (vs : List Value) :
    (q.readersContext a vs).AgreesAt (q.readersContext b vs) row := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨h₁,h₂,h₃, rfl, h₅⟩

/-- On any arrangement of input rows, an aggregate gives the same value if its
contexts agree on every row of that arrangement. Each aggregate maps or filters that
list by the values and JSON tags of its operands. -/
theorem Aggregate.eval_agrees {a b : EvalContext} (call : Aggregate)
    (rows : List (List Value)) (choice : CallChoice)
    (agree : ∀ row ∈ choice.arrange rows, a.AgreesAt b row) :
    call.eval a rows choice = call.eval b rows choice := by
  have mapped {α : Type} (f g : List Value → α)
      (eq : ∀ row ∈ choice.arrange rows, f row = g row) :
      (choice.arrange rows).map f = (choice.arrange rows).map g := List.map_congr_left eq
  have vals (e : Expr) := mapped (e.eval a) (e.eval b) fun r hr => ((agree r hr).eval e).1
  cases call <;> simp only [Aggregate.eval, vals] <;> congr 1
  all_goals first
    | apply congrArg Int.ofNat
      apply congrArg List.length
      apply List.filter_congr
      intro r hr
      simp [((agree r hr).eval _).1]
    | congr 1
      apply mapped
      intro r hr
      simp [fun e => ((agree r hr).eval e).1, fun e => ((agree r hr).eval e).2]
    | apply mapped
      intro r hr
      simp [fun e => ((agree r hr).eval e).1]

/-- Every value permitted by an aggregate on a bag is also permitted when the contexts
agree on its rows. Extremum classes read a mapped bag. Every other call uses an
arrangement of the same bag. -/
theorem callMeaning_agrees {a b : EvalContext} (call : Aggregate) (rows : Bag (List Value))
    (h : ∀ row ∈ rows, a.AgreesAt b row) {v : Value} (hv : callMeaning a call rows v) :
    callMeaning b call rows v := by
  have mapped (e : Expr) := rows.map_congr_mem (f := e.eval a) (g := e.eval b)
    fun r hr => ((h r hr).eval e).1
  cases call <;> simp only [callMeaning, Bag.aggregate_iff, Bag.arrange_iff] at hv ⊢
  all_goals first
    | simpa only [mapped] using hv
    | obtain ⟨xs, hx, rfl⟩ := hv
      refine ⟨xs, hx, ?_⟩
      apply Aggregate.eval_agrees
      intro r hr
      rw [← hx] at h
      exact h r hr

/-- A row reader depends only on the group members and, when there are none, its
empty input. Apply the two cases in the definition of {name}`readerMeaning`. -/
theorem readerMeaning_congr {α β} {f g : α → β} (b : Bag α) (empty : α)
    (same : ∀ x ∈ b, f x = g x) (fallback : f empty = g empty) :
    readerMeaning empty f b = readerMeaning empty g b := by
  apply ND.ext
  intro y
  simp only [readerMeaning, fallback]
  constructor <;> rintro (⟨x, hx, rfl⟩ | h)
  · exact Or.inl ⟨x, hx, same x hx⟩
  · exact Or.inr h
  · exact Or.inl ⟨x, hx, (same x hx).symm⟩
  · exact Or.inr h

/-- Two contexts agree in the opposite order on the same row. Reverse the equalities. -/
theorem EvalContext.AgreesAt.symm {a b : EvalContext} {r : List Value} (h : a.AgreesAt b r) :
    b.AgreesAt a r :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun i => (h.2.2.2.2 i).symm⟩

/-- A group's record relation is the same in contexts that agree on every group row
and the empty row. Preserve each aggregate value, then each reader in the scope of
those values. This includes the HAVING decision on an empty group. -/
theorem Query.groupMeaning_congr (q : Query) {a b : EvalContext} (rows : Bag (List Value))
    (h : ∀ row ∈ rows, a.AgreesAt b row) (empty : a.AgreesAt b []) :
    q.groupMeaning a rows = q.groupMeaning b rows := by
  have calls (call : Aggregate) : callMeaning a call rows = callMeaning b call rows :=
    ND.ext fun _ => ⟨callMeaning_agrees call rows h,
      callMeaning_agrees call rows fun r hr => (h r hr).symm⟩
  have reader (vs : List Value) (e : Expr) {β} (project : Value → β) :
      readerMeaning [] (fun r => project (e.eval (q.readersContext a vs) r)) rows =
        readerMeaning [] (fun r => project (e.eval (q.readersContext b vs) r)) rows :=
    readerMeaning_congr rows [] (fun r hr => congrArg project (((h r hr).readers q vs).eval e).1)
      (congrArg project ((empty.readers q vs).eval e).1)
  have column (vs) (col : Output) : columnMeaning a (q.readersContext a vs) rows col =
      columnMeaning b (q.readersContext b vs) rows col := by
    cases col with
    | scalar e => exact reader vs e id
    | aggregate call => exact calls call
  have term (vs) (t : SortTerm) : termMeaning (q.readersContext a vs) rows t =
      termMeaning (q.readersContext b vs) rows t := by
    unfold termMeaning
    split <;> first | exact reader vs _ id | rfl
  have having (vs) : havingMeaning (q.readersContext a vs) rows q.having =
      havingMeaning (q.readersContext b vs) rows q.having := by
    cases q.having <;> first | exact reader vs _ truthy | rfl
  simp only [groupMeaning, calls, column, term, having]

/-! A valid pick for an expression body gives a permitted input to its reader. -/

/-- In a forest with one root, a valid ranked result belongs to a root meaning at the supplied
stack and outer row. Apply {name}`Occurrences.sound` and extract the head of the singleton. -/
theorem Occurrences.permits_head {q cs} (ctx : EvalContext) (db : Database)
    (initial : Option Database)
    (c : (Occurrences.cons q cs .nil).Cert) (outer : Option (List Value))
    (below : Option (List EvalContext)) {r : NestedResult}
    (ran : ((Occurrences.cons q cs .nil).run ctx db initial c outer below).head?.join = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) :
    ∃ m ∈ (Occurrences.cons q cs .nil).meanings ctx db initial outer below, m r.ranked := by
  let t := Occurrences.cons q cs .nil
  have one : t.run ctx db initial c outer below = [some r] := by
    simpa only [t, Occurrences.run, List.head?_cons, Option.join_some, List.cons.injEq,
      and_true] using ran
  have good : (t.run ctx db initial c outer below).all resultReady = true := by
    simp [one, resultReady, valid, ranking]
  have ok := t.sound ctx db initial c outer good
  rw [one] at ok
  obtain ⟨_, _, eqs, perm, _⟩ := (select_cons_iff ..).mp ok
  have h := (List.cons.inj eqs).1
  change r.ranked = _ at h
  exact ⟨_, List.mem_cons_self .., h.symm ▸ perm⟩

/-- Every valid ranked result of a body at any stack is permitted on its supplied cells.
A successful run has enough levels. Apply {name}`Occurrences.permits_head` at its context. -/
theorem ExpressionBody.permits_run (b : ExpressionBody) (lower : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) (c : b.tree.Cert) {r : NestedResult}
    (ran : b.run lower db initial cells c = some r) (valid : r.valid = true)
    (ranked : r.hasRanking = true) : b.meaning lower db initial cells r.ranked := by
  unfold ExpressionBody.run at ran
  by_cases enough : b.height + 1 ≤ lower.length
  · simp only [enough, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure] at ran
    unfold ExpressionBody.meaning
    split at ran
    · rename_i ctx rest h
      rw [h]
      exact ⟨enough, Occurrences.permits_head ctx db initial c _ _ ran valid ranked⟩
    · contradiction
  · simp [enough, guard, failure, bind, Option.bind] at ran

/-- For every reader and result, a valid pick puts the rows in an arrangement of its ranking.
Use the first-group law for a scalar. Other readers keep the group order. -/
theorem ExpressionReader.arranges_pick : (k : ExpressionReader) → (pick : k.Pick) →
    (r : NestedResult) → k.ValidPick pick (some r) →
      r.ranked.arrange (selectFirst r.groups.flatten (k.first? pick))
  | .scalar, _, _, h => scalarPickValid_arrange h
  | .membership, _, _, _ | .existence, _, _, _ => Ranked.arrange_map_ofList _

/-- For every stack and prefix, any available sample result of the body has valid choices.
An unavailable sample requires nothing. Use the forest sample law at the selected depth. -/
theorem ExpressionBody.valid_sample (b : ExpressionBody) (ls : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) :
    (b.run ls db initial cells b.tree.sample).all (·.valid) = true := by
  unfold ExpressionBody.run
  by_cases enough : b.height + 1 ≤ ls.length
  · simp only [enough, guard, ↓reduceIte, bind, Option.bind, pure, Pure.pure]
    split
    · rename_i ctx rest _
      have h := b.tree.valid_sample ctx db initial (some (cells.getD [])) (some rest)
      simpa only [Occurrences.valid, ExpressionBody.tree, Occurrences.run, List.all_cons,
        List.all_nil, Bool.and_true, List.head?_cons, Option.join_some] using h
    · rfl
  · simp [enough, guard, failure, bind, Option.bind]

/-- For each body, stack, certificate and pick, assume every available answer is valid and
its selected rows arrange its ranking. Assume the read has no fault when the stack fits.
A short stack gives the missing input. Otherwise the supplied rows arrange a permitted
ranking and the input succeeds without a fault. Extract the ending and ranking from the fault. -/
theorem ExpressionBody.permits_input (b : ExpressionBody) (lower : List EvalContext) (db : Database)
    (initial : Option Database) (cells : Option (List Value)) (c : b.tree.Cert)
    (pick : Option (List Value)) (answer : Option NestedResult)
    (ran : b.run lower db initial cells c = answer)
    (ok : answer.all (·.valid) = true)
    (arranged : ∀ r, answer = some r →
      r.ranked.arrange (selectFirst r.groups.flatten pick))
    (safe : b.height < lower.length → (expressionInput answer pick).fault = .none) :
    if b.height ≥ lower.length then expressionInput answer pick = expressionInput none none
    else ∃ rank rows, b.meaning lower db initial cells rank ∧ rank.arrange rows ∧
      expressionInput answer pick = { rows, fault := .none, ending := .done } := by
  split
  · have short : ¬b.height + 1 ≤ lower.length := by omega
    have missing : answer = none := by
      rw [← ran]
      simp [ExpressionBody.run, short, guard, failure, bind, Option.bind]
    rw [missing]
    rfl
  · specialize safe (by omega)
    cases answer with
    | none => contradiction
    | some r =>
      have success : r.hasRanking = true ∧ r.ending = .done := by
        simpa [expressionInput, Bool.and_eq_true] using safe
      refine ⟨_, _, ExpressionBody.permits_run b lower db initial cells c ran ok success.1,
        arranged r rfl, ?_⟩
      simp [expressionInput, success.1, success.2]

end Belay.Sqlite.Model.Resolved
