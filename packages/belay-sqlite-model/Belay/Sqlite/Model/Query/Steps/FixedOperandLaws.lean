module

import all Belay.Sqlite.Model.Query.Calm.DirectReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.CompoundEndingAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundFillAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundPrefixesLaws
import all Belay.Sqlite.Model.Query.Steps.DirectReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.PairEndingLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.FixedOperands
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws

public section

set_option doc.verso true

/-! Fixed and operand-based endings constrain every checked compound run. -/

namespace Belay.Sqlite.Model.Resolved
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
