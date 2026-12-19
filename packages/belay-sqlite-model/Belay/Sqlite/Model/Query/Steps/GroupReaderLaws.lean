module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.GroupLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Steps.AggregateChoiceLaws
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws

public section

set_option doc.verso true

/-! The possible values of each group reader are the values of its valid choices. -/

namespace Belay.Sqlite.Model

namespace Resolved

open Belay.Sqlite.Model.Bags

/-- For any fallback that selects a member or the empty row, reading the bag gives exactly
the values obtained by reading a valid optional row. Proof sketch: use a specified member
for a nonempty bag and the fallback for an empty one. -/
theorem readerMeaning_iff {α β : Type} [BEq α] [LawfulBEq α] {fallback : List α → α}
    {empty : α} (inside : FallbackInRows fallback empty) (read : α → β) (rows : List α) (v : β) :
    readerMeaning empty read (Bag.ofList rows) v ↔ ∃ c : Option α,
      c.all rows.contains = true ∧ v = read (c.getD (fallback rows)) := by
  change (∃ row ∈ Bag.ofList rows, v = read row) ∨
      ((∀ row, row ∉ Bag.ofList rows) ∧ v = read empty) ↔ _
  simp only [Bag.mem_ofList]
  constructor
  · rintro (⟨row, m, rfl⟩ | ⟨none, rfl⟩)
    · exact ⟨some row, by simpa using m, rfl⟩
    · have h := inside rows
      exact ⟨Option.none, rfl, congrArg read (h.resolve_left (none _)).2.symm⟩
  · rintro ⟨_ | row, ok, rfl⟩
    · rcases inside rows with m | ⟨rfl, e⟩
      · exact .inl ⟨_, m, rfl⟩
      · exact .inr ⟨by simp, congrArg read e⟩
    · exact .inl ⟨row, by simpa using ok, rfl⟩

/-- A column choice is valid when the selected row belongs to its group for a scalar
expression, or when the chosen input and member are valid for its aggregate. -/
def validColumn (context : EvalContext) (rows : GroupRows) : Output → ColumnChoice → Bool
  | .scalar _, c => c.2.all rows.contains
  | .aggregate call, c => c.1.valid context rows call

/-- Evaluate a column on its selected row or aggregate input. An absent row uses the
fallback for the column, which includes the deciding extremum when applicable. -/
def readColumn (context : EvalContext) (query : Query) (readers : EvalContext) (rows : GroupRows) :
    Output × Nat → ColumnChoice → Value
  | (.scalar expr, i), c => expr.eval readers (c.2.getD (query.columnFallback context i rows))
  | (.aggregate call, _), c => call.eval context rows c.1

/-- A sort expression can select a member of its group. An output reference needs no row. -/
def validTerm (rows : GroupRows) (term : SortTerm) (c : Option (List Value)) : Bool :=
  match term.key with
  | .expression _ => c.all rows.contains
  | .output _ => c.isNone

/-- Read a sort expression on its chosen row. Output references are filled by
{name}`Query.sortValues` after the columns have been evaluated. -/
def readTerm (context : EvalContext) (query : Query) (readers : EvalContext) (rows : GroupRows)
    (term : SortTerm) (c : Option (List Value)) : Value :=
  match term.key with
  | .expression expr => expr.eval readers (c.getD (query.groupRow context rows))
  | .output _ => .null

/-- With HAVING, an explicit choice must belong to the group. Without HAVING use no row. -/
def validHaving (rows : GroupRows) : Option Expr → Option (List Value) → Bool
  | some _, c => c.all rows.contains
  | none, c => c.isNone

/-- Read HAVING using the chosen row. A group without HAVING is always kept. -/
def readHaving (context : EvalContext) (query : Query) (readers : EvalContext) (rows : GroupRows)
    (c : Option (List Value)) : Bool :=
  query.having.all fun expr => truthy (expr.eval readers (c.getD (query.groupRow context rows)))

/-- Column values permitted on a bag are exactly those read under valid column choices.
Proof sketch: select a row for a scalar or use the aggregate's certificate law. -/
theorem columnMeaning_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (p : Output × Nat) (v : Value) :
    columnMeaning context readers (Bag.ofList rows) p.1 v ↔ ∃ c,
      validColumn context rows p.1 c = true ∧ v = readColumn context query readers rows p c := by
  rcases p with ⟨expr | call, i⟩
  · rw [columnMeaning, readerMeaning_iff (columnFallback_inRows context query i)]
    exact ⟨fun ⟨row, ok, eq⟩ => ⟨({}, row), ok, eq⟩, fun ⟨c, ok, eq⟩ => ⟨c.2, ok, eq⟩⟩
  · rw [columnMeaning, callMeaning_iff]
    exact ⟨fun ⟨c, ok, eq⟩ => ⟨(c, none), ok, eq.symm⟩, fun ⟨c, ok, eq⟩ => ⟨c.1, ok, eq.symm⟩⟩

/-- A sort term permits exactly the values read with its valid choices.
Proof sketch: select a row for an expression or the placeholder for an output reference. -/
theorem termMeaning_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (term : SortTerm) (v : Value) :
    termMeaning readers (Bag.ofList rows) term v ↔ ∃ c, validTerm rows term c = true ∧
      v = readTerm context query readers rows term c := by
  rcases term with ⟨_ | _, _, _⟩
  · exact readerMeaning_iff (groupRow_inRows context query) _ _ _
  · exact ⟨fun e => ⟨none, rfl, e⟩, fun ⟨_, _, e⟩ => e⟩

/-- HAVING permits exactly the decisions read with valid choices.
Proof sketch: use the row law for a condition and the absent choice otherwise. -/
theorem havingMeaning_iff (context : EvalContext) (query : Query) (readers : EvalContext)
    (rows : GroupRows) (keep : Bool) :
    havingMeaning readers (Bag.ofList rows) query.having keep ↔ ∃ c,
      validHaving rows query.having c = true ∧ keep = readHaving context query readers rows c := by
  unfold readHaving
  cases query.having with
  | some expr => exact readerMeaning_iff (groupRow_inRows context query) _ _ _
  | none => exact ⟨fun e => ⟨none, rfl, e⟩, fun ⟨_, _, e⟩ => e⟩

end Resolved

/-! A list of independent readers can store its choices under distinct keys. -/

namespace Bags.ND

/-- Let the keys of a list be distinct. If a valid choice at each item realizes exactly its
permitted values, a list is permitted exactly when one choice per key realizes it. Validity
is required only for keys in the list. Proof sketch: extend the choices for the tail with the
choice for the head. -/
theorem mapM_iff_choices {α β κ γ : Type} [Inhabited γ] {f : α → ND β} (key : α → κ)
    (valid : α → γ → Prop) (run : α → γ → β)
    (exactAt : ∀ a b, f a b ↔ ∃ c, valid a c ∧ b = run a c)
    {items : List α} (distinct : (items.map key).Nodup) (values : List β) :
    items.mapM f values ↔ ∃ pick : κ → γ, (∀ a ∈ items, valid a (pick (key a))) ∧
      values = items.map fun a => run a (pick (key a)) := by
  classical
  induction items generalizing values with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply, ih tail, exactAt]
    constructor
    · rintro ⟨_, ⟨head, ok, rfl⟩, _, ⟨pick, good, rfl⟩, rfl⟩
      let g k := if k = key a then head else pick k
      have atHead : g (key a) = head := by simp [g]
      have later (x) (mem : x ∈ xs) : g (key x) = pick (key x) := by
        have different : key x ≠ key a := fun e => fresh (e ▸ List.mem_map_of_mem mem)
        simp [g, different]
      refine ⟨g, ?_, ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | m
        · rwa [atHead]
        · rw [later x m]; exact good x m
      · simp only [List.map_cons, atHead, List.cons.injEq, true_and]
        exact List.map_congr_left fun x mem => congrArg (run x) (later x mem).symm
    · rintro ⟨pick, good, rfl⟩
      exact ⟨_, ⟨_, good a (.head _), rfl⟩, _, ⟨pick, fun x m => good x (.tail _ m), rfl⟩, rfl⟩

end Bags.ND

end Belay.Sqlite.Model
