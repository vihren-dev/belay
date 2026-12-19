module

public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.FixedOperands
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws

public section

set_option doc.verso true

/-! Single rankings for compound queries and their operands. -/

namespace Belay.Sqlite.Model
open Bags Resolved

/-- When {name}`certainWindow` returns a ranking, the window permits exactly that ranking.
Apply the certainty law to the selected tie groups. -/
theorem Bags.Ranked.window_of_certainWindow {α : Type} [BEq α] [LawfulBEq α]
    (gs : List (List α)) (skip : Nat) (keep : Option Nat) {r : Ranked α}
    (fixed : certainWindow skip keep gs = some r) :
    window skip keep (gs.map Bag.ofList) = pure r := by
  unfold certainWindow at fixed
  split at fixed <;> cases fixed
  exact Certificates.window_of_certain _ _ _ (by assumption)

/-- If every equal pair of rows has identical values, DISTINCT fixes its output bag.
The deterministic DISTINCT law fixes each representative. The input order supplies the
default bag. -/
theorem Resolved.distinctRows_certain (cols : List Collation) (rows : List (List Value))
    (certain : equalRowsIdentical cols rows = true) :
    (Bag.ofList rows).distinct (sameOutput cols) = pure (Bag.ofList (distinctRows cols rows)) := by
  have first : Bag.firstOfEach (sameOutput cols) rows = distinctRows cols rows := by
    rw [Bag.firstOfEach_eq]
    rfl
  rw [← first]
  apply Bag.distinct_ofList
  intro x hx y hy
  refine ⟨?_, fun eq => eq ▸ sameOutput_self cols x⟩
  have single := List.all_eq_true.mp (List.all_eq_true.mp certain x hx) y hy
  intro eq
  simpa [eq] using single

/-- A compound operator whose representative test passes fixes its result bag.
UNION ALL appends both bags. The set operators choose fixed representatives before the
membership test. -/
theorem CompoundOperator.meaning_of_certain (op : CompoundOperator) (cols : List Collation)
    (left right : List (List Value)) (certain : op.keepsCertain cols left right = true) :
    op.meaning cols (Bag.ofList left) (Bag.ofList right) =
      pure (Bag.ofList (op.combine cols left right)) := by
  cases op with
  | unionAll => rw [meaning, Bag.ofList_append]; rfl
  | union =>
    rw [meaning, Bag.ofList_append]
    exact distinctRows_certain cols _ certain
  | intersect | except =>
    simp only [meaning, distinctRows_certain cols left certain, map_pure, Bag.filter_ofList]
    rfl

/-- When the fold returns rows, the fold of the bag meanings permits exactly their bag.
Apply operator certainty before passing its fixed bag to the next operator. -/
theorem Resolved.compoundFoldMeaning_of_certain {β : Type} (cols : List Collation)
    (read : β → List (List Value)) (terms : List (CompoundOperator × β))
    (left out : List (List Value)) (fixed : certainCompoundRows cols read terms left = some out) :
    compoundFoldMeaning cols (fun i => Bag.ofList (read i)) terms (Bag.ofList left) =
      pure (Bag.ofList out) := by
  let test := fun op l r (_ : OperatorChoice op) => op.keepsCertain cols l r
  have fold {ts : List (CompoundOperator × β)} (rows : List (List Value)) (flag : Bool)
      (passed : (combinedRows cols read test ts (CompoundChoices.sample _) (rows, flag)).2) :
      compoundFoldMeaning cols (fun i => Bag.ofList (read i)) ts (Bag.ofList rows) =
        pure (Bag.ofList
          (combinedRows cols read test ts (CompoundChoices.sample _) (rows, flag)).1) ∧
        flag = true := by
    induction ts generalizing rows flag with
    | nil => exact ⟨rfl, passed⟩
    | cons term rest ih =>
      obtain ⟨op, i⟩ := term
      obtain ⟨tail, keep⟩ := ih _ _ passed
      obtain ⟨flagged, certain⟩ := Bool.and_eq_true_iff.mp keep
      exact ⟨by rw [compoundFoldMeaning, op.meaning_of_certain _ _ _ certain, pure_bind]
                exact tail, flagged⟩
  let acc := combinedRows cols read test terms (CompoundChoices.sample _) (left, true)
  change (if acc.2 then some acc.1 else none) = some out at fixed
  split at fixed <;> try contradiction
  cases fixed
  exact (fold left true (by assumption)).1

namespace Resolved

/-- If the children have fixed rankings and the compound test succeeds, the compound
permits exactly the returned ranking. Fold the fixed operand bags, then apply the law
of the bound window to the compound records. -/
theorem Compound.meaning_of_onlyRanking (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (ND (Ranked (List Value))))
    (ranks : List (Ranked (List Value))) (hc : (children.mapM id : ND _) = pure ranks)
    {r : Ranked (List Value)} (fixed : cmp.onlyRanking ctx q outer ranks = some r) :
    cmp.occurrenceMeaning ctx q outer children = pure r := by
  obtain ⟨bound, binds, fixed⟩ := Option.bind_eq_some_iff.mp fixed
  simp only [guard] at fixed
  split at fixed <;> try contradiction
  rename_i count
  dsimp only [bind, Option.bind] at fixed
  obtain ⟨rows, combined, fixed⟩ := Option.bind_eq_some_iff.mp fixed
  obtain ⟨win, window, eq⟩ := Option.bind_eq_some_iff.mp fixed
  cases eq
  have fold_ := compoundFoldMeaning_of_certain _ _ _ _ _ combined
  simp only [Bag.ofList_sample] at fold_
  have lengthEq := beq_iff_eq.mp count
  have first : 0 < ranks.length := by omega
  simp only [List.getElem?_eq_getElem first, Option.getD_some] at fold_
  apply ND.ext
  intro out
  simp [occurrenceMeaning, binds, hc, ND.pure_apply, beq_iff_eq.mp count, fold_,
    Query.rankWindowMeaning, Bag.map_ofList, Ranked.rank_ofList _ bound.recordOrder_total
      bound.recordOrder_trans,
    Ranked.window_of_certainWindow _ _ _ window]


/-! The bag of rows after each prefix of a compound query. -/

/-- For the empty operator list the two starting row lists must be permutations.
For a nonempty list the starting rows must be permutations, and the same condition must
hold after combining the next inputs with the actual and default operator choices. -/
def PrefixBags (cols : List Collation) (actual reference : Nat → List (List Value))
    (choose : OperandChoices) : List (CompoundOperator × Nat) →
      List (List Value) → List (List Value) → Prop
  | [], l, r => l.Perm r
  | (op,i) :: tail, l, r => l.Perm r ∧ PrefixBags cols actual reference choose tail
      (op.combine cols l (actual i) (choose i op)) (op.combine cols r (reference i))

/-- For every operator list, {name}`PrefixBags` implies that the starting rows are
permutations. Both the empty and the nonempty list require this condition. -/
theorem PrefixBags.start {cols a b choose terms l r}
    (h : PrefixBags cols a b choose terms l r) : l.Perm r := by
  cases terms with
  | nil => exact h
  | cons step _ => cases step; exact h.1

/-- For every numbered operator list, assume the following conditions.

* Each supplied operand bag agrees with its actual input. An absent input requires nothing.
* Index lookup selects the operator choice at each corresponding position.
* The starting rows are permutations, and the actual fold accepts the choices.
* The reference rows pass {name}`fixedPrefixes`.

Then the two lists of starting rows and every pair of combined prefixes have equal bags.
Induct over the operators. A valid choice belongs to the single bag given by representative
certainty. An empty left side of EXCEPT or INTERSECT makes a missing right input irrelevant. -/
theorem prefixBags_of_numberTerms (cols : List Collation) (a : Nat → List (List Value))
    (input : Nat → Option (List (List Value)))
    (same : ∀ i rows, input i = some rows → (a i).Perm rows)
    (ops : List CompoundOperator) (start : Nat)
    (choices : CompoundChoices ops) (choose : OperandChoices)
    (lookup : ∀ j op, choose (start+j) op = CompoundChoices.atPosition ops choices j op)
    (left right : List (List Value)) (perm : left.Perm right)
    (ok : (combinedRows cols a CompoundOperator.validChoice (numberTerms ops start).val
      ((numberTerms ops start).property.symm ▸ choices) (left,true)).2)
    (certain : fixedPrefixes cols input (numberTerms ops start).val right) :
    PrefixBags cols a (fun i => (input i).getD []) choose
      (numberTerms ops start).val left right := by
  induction ops generalizing start left right with
  | nil => exact perm
  | cons op ops ih =>
    let terms := numberTerms ops (start+1)
    have first : choose start op = choices.1 := by
      simpa [CompoundChoices.atPosition] using lookup 0 op
    have later (j op') : choose (start+1+j) op' =
        CompoundChoices.atPosition ops choices.2 j op' := by
      simpa [Nat.add_assoc, Nat.add_comm 1 j, CompoundChoices.atPosition] using lookup (j+1) op'
    have pair : ((numberTerms (op :: ops) start).property.symm ▸ choices) =
        (choices.1, terms.property.symm ▸ choices.2) := by
      have gen {tail : List (CompoundOperator × Nat)} (h : compoundOperators tail = ops) :
          (congrArg (op :: ·) h).symm ▸ choices = (choices.1, h.symm ▸ choices.2) := by
        cases h; rfl
      exact gen terms.property
    rw [pair] at ok
    let l := op.combine cols left (a start) choices.1
    let b := fun i => (input i).getD []
    let r := op.combine cols right (b start)
    let valid := op.validChoice left (a start) choices.1
    change (combinedRows cols a CompoundOperator.validChoice terms.val
      (terms.property.symm ▸ choices.2) (l,true && valid)).2 = true at ok
    have flags {ts : List (CompoundOperator × Nat)} (read : Nat → List (List Value))
        (test : (o : CompoundOperator) → List (List Value) → List (List Value) →
          OperatorChoice o → Bool)
        (c : CompoundChoices (compoundOperators ts)) (rows : List (List Value)) (flag : Bool)
        (pass : (combinedRows cols read test ts c (rows,flag)).2) : flag = true := by
      induction ts generalizing rows flag with
      | nil => exact pass
      | cons step rest ih => exact (Bool.and_eq_true_iff.mp
          (ih c.2 _ _ pass)).1
    have checked : valid := by simpa using flags _ _ _ _ _ ok
    change (_ && fixedPrefixes cols input terms.val r) = true at certain
    obtain ⟨step, tail⟩ := Bool.and_eq_true_iff.mp certain
    have allowed := op.meaning_of_validChoice cols left (a start) choices.1 checked
    rw [Bag.ofList_eq_iff.mpr perm] at allowed
    have stable : l.Perm r := by
      cases h : input start with
      | some rs =>
        have keep : op.keepsCertain cols right rs := by simpa [b,h] using step
        rw [Bag.ofList_eq_iff.mpr (same start rs h),
          op.meaning_of_certain cols right rs keep] at allowed
        simpa [r,b,h] using Bag.ofList_eq_iff.mp allowed
      | none =>
        have skip : (op = .except ∨ op = .intersect) ∧ right = [] := by simpa [h,b] using step
        obtain ⟨opEq,rfl⟩ := skip
        obtain rfl | rfl := opEq <;>
          rw [CompoundOperator.meaning_of_certain _ cols [] (a start) (by rfl)] at allowed <;>
          exact Bag.ofList_eq_iff.mp allowed
    exact ⟨perm, by
      rw [first]
      apply ih (start+1) choices.2 later l r stable _ tail
      simpa only [checked, Bool.and_true] using ok⟩

/-! Agreement on the operands that fill a compound query window. -/

/-- A definite reference ending fixes the actual ending. An uncertain reference
ending imposes no condition. -/
def RunEnd.Refines (ref actual : RunEnd) : Prop := ref ≠ .may → actual = ref

/-- For every pair of endings related by refinement, materializing the two operands
preserves refinement. Every uncertainty stays uncertain in a temporary table. -/
theorem RunEnd.Refines.table {ref actual : RunEnd} (h : ref.Refines actual) :
    ref.intoTable.Refines actual.intoTable := by
  intro known
  have definite : ref ≠ .may := by rintro rfl; exact known rfl
  rw [h definite]

/-- The two temporary-table states satisfy both conditions.

* When the reference ending is definite, the actual state has the same ending.
* When the reference ending is successful, every subsequent prefix has the same bag.
  All other reference endings impose no requirement on the rows. -/
def FillAgrees (cols : List Collation) (a b : Nat → List (List Value)) (choose : OperandChoices)
    (tail : List (CompoundOperator × Nat)) (actual ref : List (List Value) × RunEnd) : Prop :=
  ref.2.Refines actual.2 ∧ (ref.2 = .done → PrefixBags cols a b choose tail actual.1 ref.1)

/-- Assume each definite reference operand ending fixes its actual ending, and the two
starting states satisfy {name}`FillAgrees` for the whole operator list. After materializing
its first part with the respective choices, the resulting states satisfy {name}`FillAgrees`
for the suffix. Induct on the first part. A stopped state keeps its ending. An empty-left
skip gives the empty rows of its full set operation. Each executed operator advances the
prefix condition by one step. -/
theorem fill_agrees (actual ref : EvalContext) (cmp : Compound) (outer : List Value)
    (choose : OperandChoices) (before tail : List (CompoundOperator × Nat))
    (sa sb : List (List Value) × RunEnd)
    (ends : ∀ i, (ref.subqueries i outer).ending.Refines (actual.subqueries i outer).ending)
    (start : FillAgrees cmp.collations (fun i => (actual.subqueries i outer).rows)
      (fun i => (ref.subqueries i outer).rows) choose (before ++ tail) sa sb) :
    FillAgrees cmp.collations (fun i => (actual.subqueries i outer).rows)
      (fun i => (ref.subqueries i outer).rows) choose tail
      (fillSteps actual cmp outer sa before choose) (fillSteps ref cmp outer sb before) := by
  induction before generalizing sa sb with
  | nil => exact start
  | cons step rest ih =>
    obtain ⟨op,i⟩ := step
    obtain ⟨la,ea⟩ := sa
    obtain ⟨lb,eb⟩ := sb
    obtain ⟨refines, aligned⟩ := start
    change RunEnd.Refines eb ea at refines
    change (eb = .done → _ ) at aligned
    apply ih
    cases eb with
    | may => exact ⟨fun no => False.elim (no rfl), fun nope => by cases nope⟩
    | mismatch | function | overflow _ =>
      have eq := refines (by simp)
      subst ea
      exact ⟨fun _ => rfl, fun nope => by cases nope⟩
    | done =>
      have eq := refines (by simp)
      subst ea
      have ⟨perm,next⟩ := aligned rfl
      have empty : la.isEmpty = lb.isEmpty := by
        cases la <;> cases lb <;> simp_all
      have follow := (ends i).table
      cases op with
      | unionAll | union => exact ⟨follow, fun _ => next⟩
      | intersect | except =>
        by_cases short : lb.isEmpty
        · have refNil := List.isEmpty_iff.mp short
          subst lb
          have actNil := List.Perm.nil_eq perm.symm
          change [] = la at actNil
          subst la
          dsimp only [Prod.fst] at next
          have perm := next.start
          change List.Perm _ [] at perm
          have zero := List.Perm.nil_eq perm.symm
          rw [← zero] at next
          exact ⟨fun _ => rfl, fun _ => next⟩
        · simp only [FillAgrees, empty, short, Bool.false_eq_true, ↓reduceIte]
          exact ⟨follow, fun _ => next⟩

end Resolved

end Belay.Sqlite.Model
