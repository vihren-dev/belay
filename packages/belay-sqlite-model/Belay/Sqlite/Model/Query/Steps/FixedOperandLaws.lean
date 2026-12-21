module

public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.FixedOperands
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.CompoundLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundStepLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.PairEndingLaws

public section

set_option doc.verso true

/-! Summarize the operand runs needed to determine a compound ending. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each index in the chain, assume that each definite ending agrees with the run
and each supplied count equals its row count. Missing or uncertain endings impose no ending
condition. If the summary returns a definite ending, the chain has that ending. Induct on the chain:
a full window skips its suffix and a successful operand advances the counters. -/
theorem directSummary_correct (ctx : EvalContext) (outer : List Value)
    (read : Nat → Option RunEnd × Option Nat) (count : WindowCount) (indices : List Nat)
    (ends : ∀ i e, i ∈ indices → (read i).1 = some e → e ≠ .may →
      (ctx.subqueries i outer).ending = e)
    (sizes : ∀ i n, i ∈ indices → (read i).2 = some n →
      (ctx.subqueries i outer).rows.length = n)
    {e : RunEnd} (answered : directSummary read count indices = some e) (known : e ≠ .may) :
    directTerms ctx outer count indices = e := by
  induction indices generalizing count with
  | nil => cases answered; rfl
  | cons i tail ih =>
    rw [directSummary] at answered
    rw [directTerms]
    split at answered <;> rename_i limit
    · cases answered; simp [limit]
    simp only [limit]
    obtain ⟨le, picked, answered⟩ := Option.bind_eq_some_iff.mp answered
    have certain : le ≠ .may := by
      rintro rfl
      exact known (by simpa [RunEnd.direct] using answered.symm)
    rw [ends _ _ List.mem_cons_self picked certain]
    cases h : le.direct count with
    | function | mismatch | may | overflow _ => simpa [h] using answered
    | done =>
      simp only [h] at answered
      cases tail with
      | nil => cases answered; rfl
      | cons j rest =>
        obtain ⟨n, size, complete⟩ := Option.bind_eq_some_iff.mp answered
        rw [sizes _ _ List.mem_cons_self size]
        exact ih _ (fun i e m => ends i e (List.mem_cons_of_mem _ m))
          (fun i n m => sizes i n (List.mem_cons_of_mem _ m)) complete

/-- A reversed series of UNION ALL terms feeds its operand indices to the direct
chain in written order. Each step adds its right operand to the remaining chain. -/
theorem chainEnd_unionAll (ctx : EvalContext) (cmp : Compound) (outer : List Value)
    (count : WindowCount) (steps : List (CompoundOperator × Nat)) (tail : List Nat)
    (choices : OperandChoices) (direct : steps.all (fun step => step.1 == .unionAll)) :
    chainEnd ctx cmp outer (some count) steps tail choices =
      directTerms ctx outer count (cmp.first :: (steps.reverse.map Prod.snd ++ tail)) := by
  induction steps generalizing tail with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨op, i⟩ := step
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at direct
    obtain ⟨rfl, later⟩ := direct
    simpa [chainEnd] using ih (i :: tail) later

/-- A supplied operand bag belongs to an index in the forest. Move past one sibling for
each successor index. -/
theorem Occurrences.rowsAt_lt (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (i : Nat) (rs : List (List Value)) (supplied : t.rowsAt ctx db initial outer i = some rs) :
    i < t.queries.length := by
  induction t generalizing i with
  | nil => cases supplied
  | cons q cs ss _ ih =>
    cases i with
    | zero => simp [queries]
    | succ i => exact Nat.succ_lt_succ (ih i supplied)

/-- Each supplied operand bag agrees with every valid ranked run at its index.
Select the indexed sibling and apply the first-sibling listing law. -/
theorem Occurrences.rowsAt_perm (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (c : t.Cert) (i : Nat) (rs : List (List Value))
    (supplied : t.rowsAt ctx db initial outer i = some rs)
    (r : NestedResult) (ran : ((t.run ctx db initial c outer)[i]?).join = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) : r.groups.flatten.Perm rs := by
  induction t generalizing i with
  | nil => cases supplied
  | cons q cs ss _ ih =>
    cases i with
    | zero => exact Occurrences.firstRows_perm ctx db initial _ _ _ supplied ran valid ranking
    | succ i => exact ih c.2.2 i supplied ran

/-- Assume equal numbers of summaries and results, with a ranking for every result.
Each supplied size must count the rows of every valid ranked result at its index.
Each definite operand summary must guarantee its result. If direct demand gives a definite
ending, every valid compound run gives that ending and success supplies a ranking. A child
advances the same window counters in both calculations. A full window needs no later ending. -/
theorem Compound.directEnding_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ends : List (Option RunEnd)) (results : List (Option NestedResult))
    (sizes : Nat → Option Nat) (count : ends.length = results.length)
    (size : ∀ i n, sizes i = some n → ∀ r, (results[i]?).join = some r →
      r.valid = true → r.hasRanking = true → r.groups.flatten.length = n)
    (ranks : results.all (·.any (·.hasRanking)))
    (guaranteed : ∀ (i : Nat) (e : RunEnd), (ends[i]?).join = some e → e ≠ .may →
      e.Guarantees ((results[i]?).join))
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest))
    {e : RunEnd} (answered : cmp.directEnding ctx q ends sizes = some e) (known : e ≠ .may) :
    e.Guarantees (cmp.runOccurrences ctx q outer results block choices) := by
  obtain ⟨bound, binds, answered⟩ := Option.bind_eq_some_iff.mp answered
  simp only [guard] at answered
  split at answered <;> try contradiction
  rename_i checked
  obtain ⟨checked, width⟩ := Bool.and_eq_true_iff.mp checked
  have arity := count.symm.trans (beq_iff_eq.mp width)
  obtain ⟨order, direct⟩ := Bool.and_eq_true_iff.mp checked
  simp only [runOccurrences, arity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    pure, RunEnd.Guarantees, Option.some.injEq, exists_eq_left', Bool.and_eq_true]
  rintro ⟨⟨valid, _⟩, _⟩
  refine ⟨?_, by simp [binds, ranks]⟩
  let steps := (numberTerms (compoundOperators cmp.rest) 1).val
  let localCmp := {cmp with first := 0, rest := steps}
  let runs := results.map (·.getD {ending := .may})
  let localCtx := {ctx with subqueries := fun (i : Nat) _ =>
    {rows := (runs[i]?.map (fun r : NestedResult => r.groups.flatten)).getD [], fault := .none,
      ending := (runs[i]?.map NestedResult.ending).getD .may}}
  change localCmp.ending localCtx q outer _ = _
  unfold Compound.ending
  simp only [order, ↓reduceIte, show q.bindWindow localCtx.parameters = some bound from binds,
    Option.map_some]
  rw [chainEnd_unionAll _ _ _ _ _ _ _ (by simpa [localCmp, steps] using direct)]
  simp only [localCmp, List.reverse_reverse, List.append_nil]
  apply directSummary_correct localCtx outer _ _ _ _ _ answered known
  · intro i end_ _ picked definite
    obtain ⟨r, ran, law⟩ := guaranteed i end_ picked definite
    cases pos : results[i]? with
    | none => simp [pos] at ran
    | some opt =>
      have present : opt = some r := by simpa [pos] using ran
      subst opt
      have flag := List.all_eq_true.mp valid _ (List.mem_map_of_mem
        (f := fun x : Option NestedResult => x.getD {ending := .may}) (List.mem_of_getElem? pos))
      simpa [localCtx, runs, List.getElem?_map, pos] using (law flag).1
  · intro i n member picked
    have inRange : i < results.length := by
      change i ∈ 0 :: steps.map Prod.snd at member
      rcases List.mem_cons.mp member with rfl | m
      · omega
      obtain ⟨step, inside, rfl⟩ := List.mem_map.mp m
      have h := mem_numberTerms_lt (compoundOperators cmp.rest) 1 step inside
      simpa [arity, Nat.add_comm, compoundOperators_length] using h
    have pos := List.getElem?_eq_getElem inRange
    have ranked := List.all_eq_true.mp ranks _ (List.getElem_mem inRange)
    cases ran : results[i] with
    | none => simp [ran] at ranked
    | some r =>
      have rank : r.hasRanking := by simpa [ran] using ranked
      have flag := List.all_eq_true.mp valid _ (List.mem_map_of_mem
        (f := fun x : Option NestedResult => x.getD {ending := .may}) (List.getElem_mem inRange))
      simp [ran] at flag
      have len := size i n picked r (by simp [pos, ran]) flag rank
      simpa [localCtx, runs, List.getElem?_map, pos, ran] using len

/-! Fixed and operand-based endings constrain every checked compound run. -/

open Bags

/-- Assume the summaries and results have equal length, each result has a ranking, and
the compound window binds if the reported ending is success. Each supplied operand bag must have an
index in range and give the rows of every valid ranked run at that index. Each definite summary must
guarantee its result. If the prefix test gives a definite ending, every valid
compound run has that ending, with a ranking on success. Use prefix agreement to transfer
the reference demand calculation to the actual operands and representative choices. -/
theorem Compound.fixedEnding_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ends : List (Option RunEnd)) (results : List (Option NestedResult))
    (input : Nat → Option (List (List Value))) (count : ends.length = results.length)
    (ranks : results.all (·.any (·.hasRanking)))
    (scope : ∀ i rs, input i = some rs → i < results.length)
    (listed : ∀ i rows, input i = some rows → ∀ r, (results[i]?).join = some r →
      r.valid = true → r.hasRanking = true → r.groups.flatten.Perm rows)
    (guaranteed : ∀ (i : Nat) (e : RunEnd), (ends[i]?).join = some e → e ≠ .may →
      e.Guarantees ((results[i]?).join))
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest))
    {e : RunEnd} (answered : cmp.fixedEnding ctx q outer ends input = some e) (known : e ≠ .may)
    (window : e = .done → (q.bindWindow ctx.parameters).isSome) :
    e.Guarantees (cmp.runOccurrences ctx q outer results block choices) := by
  let ops := compoundOperators cmp.rest
  let terms := numberTerms ops 1
  let localCmp := {cmp with first := 0, rest := terms.val}
  let runs := results.map (·.getD {ending := .may})
  let a := fun (i : Nat) => (runs[i]?.map (fun r : NestedResult => r.groups.flatten)).getD []
  let b := fun (i : Nat) => (input i).getD []
  let act := {ctx with subqueries := fun i _ =>
    {rows := a i, ending := (runs[i]?.map NestedResult.ending).getD .may, fault := .none}}
  let ref := {ctx with subqueries := fun i _ =>
    {rows := b i, fault := .none,
      ending := if (input i).isSome then (ends[i]?.join).getD .may else .may}}
  let choose : OperandChoices := fun i => CompoundChoices.atPosition ops choices (i-1)
  unfold fixedEnding at answered
  simp only [guard] at answered
  split at answered <;> try contradiction
  rename_i length
  simp only [pure_bind] at answered
  obtain ⟨first, hfirst, answered⟩ := Option.bind_eq_some_iff.mp answered
  split at answered <;> try contradiction
  rename_i certain
  have arity := count.symm.trans (beq_iff_eq.mp length)
  have out : localCmp.ending ref q outer = e := Option.some.inj answered
  simp only [runOccurrences, arity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    pure, RunEnd.Guarantees, Option.some.injEq, exists_eq_left', Bool.and_eq_true]
  rintro ⟨⟨valid, legal⟩, _⟩
  refine ⟨?_, fun done => by simp [window done, ranks]⟩
  have rows (i : Nat) (rs : List (List Value)) (supplied : input i = some rs)
      (inside : i < results.length) : (a i).Perm rs := by
    have pos := List.getElem?_eq_getElem inside
    have rank := List.all_eq_true.mp ranks _ (List.getElem_mem inside)
    cases h : results[i] with
    | none => simp [h] at rank
    | some r =>
      have flag := List.all_eq_true.mp valid _ (List.mem_map_of_mem
        (f := fun x : Option NestedResult => x.getD {ending := .may}) (List.getElem_mem inside))
      simp [h] at flag
      have rsEq := listed i rs supplied r (by simp [pos,h]) flag (by simpa [h] using rank)
      simpa [a,runs,List.getElem?_map,pos,h] using rsEq
  have flags (i : Nat) :
      (ref.subqueries i outer).ending.Refines (act.subqueries i outer).ending := by
    intro k
    cases hv : input i with
    | none => simp [ref,hv] at k
    | some _ =>
      simp only [ref, hv, Option.isSome_some, ↓reduceIte] at k ⊢
      cases z : (ends[i]?).join with
      | none => simp [z] at k
      | some value =>
        simp only [z, Option.getD_some] at k
        obtain ⟨r, ran, law⟩ := guaranteed i value z k
        cases pos : results[i]? with
        | none => simp [pos] at ran
        | some o =>
          have eq : o = some r := by simpa [pos] using ran
          subst o
          have flag := List.all_eq_true.mp valid _ (List.mem_map_of_mem
            (f := fun x : Option NestedResult => x.getD {ending := .may})
            (List.mem_of_getElem? pos))
          simpa [ref, act, runs, List.getElem?_map, pos,z,hv] using (law flag).1
  have aligns i rs h := rows i rs h (scope i rs h)
  have align := prefixBags_of_numberTerms cmp.collations a input aligns ops 1 choices choose
    (by intro j op; simp [choose, Nat.add_comm]) (a 0) first (aligns 0 first hfirst) legal certain
  have selected (i : Nat) (known : (ref.subqueries i outer).ending ≠ .may) :
      (a i).Perm (b i) := by
    cases h : input i with
    | none => simp [ref,h] at known
    | some rs => simpa [b,h] using aligns i rs h
  change localCmp.ending act q outer choose = e
  rw [← out] at known ⊢
  apply localCmp.ending_refines act ref q outer choose rfl selected flags _ known
  simpa [ref,act,localCmp,b,hfirst] using align

/-- Suppose the operand summaries and results have equal length and each result has a
ranking. Each supplied bag has an index in range and gives the rows of each valid ranked
result at that index. Each definite operand summary guarantees its result. If the demand
test returns a definite ending, each valid compound run gives that ending, with a ranking on
success. A missing or uncertain demand answer imposes no condition. Apply the law of the
first rule that returned an answer. -/
theorem Compound.operandEnding_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (ends : List (Option RunEnd)) (results : List (Option NestedResult))
    (input : Nat → Option (List (List Value))) (count : ends.length = results.length)
    (ranks : results.all (·.any (·.hasRanking)))
    (scope : ∀ i rs, input i = some rs → i < results.length)
    (listed : ∀ i rows, input i = some rows → ∀ r, (results[i]?).join = some r →
      r.valid = true → r.hasRanking = true → r.groups.flatten.Perm rows)
    (guaranteed : ∀ (i : Nat) (e : RunEnd), (ends[i]?).join = some e → e ≠ .may →
      e.Guarantees ((results[i]?).join))
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest))
    {e : RunEnd} (answered : cmp.operandEnding ctx q outer ends input = some e) (known : e ≠ .may) :
    e.Guarantees (cmp.runOccurrences ctx q outer results block choices) := by
  unfold operandEnding at answered
  split at answered <;> rename_i window
  case isFalse =>
    obtain ⟨computed, fails⟩ := Option.filter_eq_some_iff.mp answered
    apply cmp.fixedEnding_guarantees ctx q outer ends results input count ranks scope listed
      guaranteed block choices computed known
    intro done
    simp [done] at fails
  cases h : cmp.directEnding ctx q ends (fun i => (input i).map List.length) with
  | some out =>
    simp [h] at answered
    subst out
    apply cmp.directEnding_guarantees ctx q outer ends results _ count _ ranks guaranteed
      block choices h known
    intro i n hn r hr valid ranked
    obtain ⟨rs, fixed, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact (listed i rs fixed r hr valid ranked).length_eq
  | none =>
    simp only [h, Option.orElse_none] at answered
    cases pair : cmp.pairEnding q ctx ends (input 0) with
    | some out =>
      simp [pair] at answered
      subst out
      apply cmp.pairEnding_guarantees ctx q outer ends results count _ _ ranks window
        guaranteed block choices pair known
      intro rs r fixed ran valid ranked
      have first := listed 0 rs fixed r (by simpa [List.head?_eq_getElem?] using ran)
      exact (first valid ranked).length_eq
    | none =>
      apply cmp.fixedEnding_guarantees ctx q outer ends results input count ranks scope
        listed guaranteed block choices _ known (fun _ => window)
      simpa only [pair, Option.orElse_none] using answered

end Belay.Sqlite.Model.Resolved
