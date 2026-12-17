module

import Belay.Sqlite.Model.Forms.QuerySourceLaws
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.OperandRankingLaws
public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws

public section

set_option doc.verso true

/-! Relate the ending of a two-operand compound query to its operand runs. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For any two-operand run, replacing the left rows by another list of the same
length and keeping both endings gives the same ending. UNION needs no length. A set operator needs
only left emptiness. A direct chain passes the left length to its window counters. -/
theorem twoEnd_equal (ctx : EvalContext) (q : Query) (op : CompoundOperator)
    (left : List (List Value)) (outer : List Value) (cols : List Collation)
    (choice : OperandChoices)
    (size : op ≠ .union → (ctx.subqueries 0 outer).rows.length = left.length) :
    ({first := 0, rest := [(op,1)], collations := cols} : Compound).ending ctx q outer choice =
      CompoundOperator.twoEnd ctx q op left (ctx.subqueries 0 outer).ending
        (ctx.subqueries 1 outer).ending := by
  by_cases union : op = .union
  · subst op
    simp only [CompoundOperator.twoEnd, Compound.ending, Compound.terms_eq,
      List.reverse_cons, List.reverse_nil, List.nil_append, chainEnd, stepEnd,
      fillSteps, List.foldl_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_true, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte]
    split <;> try rfl
  have lengths := size union
  have empty : (ctx.subqueries 0 outer).rows.isEmpty = left.isEmpty := by
    cases h : (ctx.subqueries 0 outer).rows <;> cases left <;> simp_all
  cases op <;> simp only [CompoundOperator.twoEnd, Compound.ending, Compound.terms_eq,
    List.reverse_cons, List.reverse_nil, List.nil_append, chainEnd, stepEnd,
    fillSteps, List.foldl_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, empty]
  all_goals split <;> try rfl
  all_goals cases window : q.bindWindow ctx.parameters <;> simp [directTerms, lengths]
  all_goals repeat' first | split | apply congrArg
  all_goals simp_all [directTerms, lengths, empty]
/-- If the compound has two available operands, its ending only reads their endings
and, except for UNION, the cardinality of the first operand. A valid run gives the computed ending
when the operand summaries agree. Success also needs the window and both rankings. -/
theorem Compound.pairRun_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (op : CompoundOperator) (index : Nat) (terms : cmp.rest = [(op,index)])
    (outer : List Value) (left right : NestedResult) (rows : List (List Value))
    (window : (q.bindWindow ctx.parameters).isSome)
    (ranks : left.hasRanking = true ∧ right.hasRanking = true)
    (e : RunEnd) (stable : left.valid = true → right.valid = true →
      (op ≠ .union → left.groups.flatten.length = rows.length) ∧
        CompoundOperator.twoEnd ctx q op rows left.ending right.ending = e)
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest)) :
    e.Guarantees (cmp.runOccurrences ctx q outer [some left,some right] block choices) := by
  rcases cmp with ⟨first,rest,cols⟩
  change rest = _ at terms
  subst rest
  simp only [Compound.runOccurrences, List.length_cons, List.length_nil, Nat.reduceAdd,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, RunEnd.Guarantees,
    Option.some.injEq, exists_eq_left', Bool.and_eq_true]
  rintro ⟨⟨valid, _⟩, _⟩
  obtain ⟨lengths, answer⟩ := stable (by simpa using
    (List.all_eq_true.mp valid _ (List.mem_cons_self ..))) (by simpa using
    (List.all_eq_true.mp valid _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  refine ⟨?_, by simp [window, ranks.1, ranks.2]⟩
  let localCtx := { ctx with subqueries := fun (i : Nat) _ =>
    let r : Option NestedResult := [left,right][i]?
    { rows := (r.map (fun v : NestedResult => v.groups.flatten)).getD [], fault := .none,
      ending := (r.map NestedResult.ending).getD .may } }
  have eq := twoEnd_equal localCtx q op rows outer cols
    (fun i => CompoundChoices.atPosition _ choices (i - 1)) lengths
  exact eq.trans answer
/-- A result whose definite summary guarantees its run has an ending among the summary's
alternatives whenever its choices are valid. A refused summary includes every ending. -/
private theorem RunEnd.mem_alternatives (e : RunEnd) (r : NestedResult)
    (guaranteed : e ≠ .may → e.Guarantees (some r)) (valid : r.valid = true) :
    r.ending ∈ e.alternatives := by
  by_cases h : e = .may
  · subst e
    cases ending : r.ending <;> simp [alternatives]
  · obtain ⟨_, eq, law⟩ := guaranteed h
    cases eq
    simp [alternatives, h, (law valid).1]

/-- Assume the window binds, there are as many summaries as results, and each result has
a ranking. Each definite operand summary must guarantee its result. Each valid ranked left
result must have the supplied size when one is available. If the pair summary gives a
definite ending, each valid run has that ending and success supplies a ranking. An uncertain
summary requires nothing. The summary checks each possible
pair of endings. The demand law uses only those endings and the left size. -/
theorem Compound.pairEnding_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (summaries : List (Option RunEnd)) (results : List (Option NestedResult))
    (count : summaries.length = results.length) (left : Option (List (List Value)))
    (size : ∀ rows r, left = some rows → results.head?.join = some r →
      r.valid = true → r.hasRanking = true → r.groups.flatten.length = rows.length)
    (ranks : results.all (·.any (·.hasRanking))) (window : (q.bindWindow ctx.parameters).isSome)
    (guaranteed : ∀ (i : Nat) (e : RunEnd), (summaries[i]?).join = some e → e ≠ .may →
      e.Guarantees ((results[i]?).join))
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest))
    {e : RunEnd} (answered : cmp.pairEnding q ctx summaries left = some e) (known : e ≠ .may) :
    e.Guarantees (cmp.runOccurrences ctx q outer results block choices) := by
  unfold pairEnding at answered
  split at answered <;> try contradiction
  rename_i op ix terms
  split at answered <;> try contradiction
  rename_i le re
  obtain ⟨rows, fixed, answered⟩ := Option.bind_eq_some_iff.mp answered
  dsimp only at answered
  split at answered <;> cases answered <;> try contradiction
  rename_i stable
  cases results with
  | nil => simp at count
  | cons l rest =>
    cases rest with
    | nil => simp at count
    | cons r more =>
      cases more with
      | cons _ _ => simp at count
      | nil =>
        cases l with
        | none => simp at ranks
        | some l =>
          cases r with
          | none => simp at ranks
          | some r =>
            simp at ranks
            refine cmp.pairRun_guarantees ctx q op ix terms outer l r rows window ranks _
              (fun vl vr => ⟨fun needed => size _ _ (by simpa [needed] using fixed)
                rfl vl ranks.1, ?_⟩) block choices
            exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp stable _
              (le.mem_alternatives l (guaranteed 0 le rfl) vl)) _
              (re.mem_alternatives r (guaranteed 1 re rfl) vr))
end Belay.Sqlite.Model.Resolved
