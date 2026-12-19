module

import Belay.Sqlite.Model.Forms.QuerySourceLaws
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.SelectCompoundRulesLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws

public section

set_option doc.verso true

/-! Readiness of compound queries under the structural certificate checks. -/

namespace Belay.Sqlite.Model.Resolved

/-- Each numbered step names an operand below the position after the last step. -/
theorem mem_numberTerms_lt (ops : List CompoundOperator) (start : Nat)
    (step : CompoundOperator × Nat) (mem : step ∈ (numberTerms ops start).val) :
    step.2 < start + ops.length := by
  induction ops generalizing start with
  | nil => cases mem
  | cons op ops ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have h := ih (start + 1) later
      simp only [List.length_cons]
      omega

/-- There is one operator for each right operand. Induct on the list of operands. -/
theorem compoundOperators_length {β : Type} (terms : List (CompoundOperator × β)) :
    (compoundOperators terms).length = terms.length := by
  induction terms with
  | nil => rfl
  | cons step rest ih => simpa [compoundOperators] using ih

/-- A compound with the correct operand count and a bound window succeeds on every
valid choice if each operand guarantees success. Each numbered operand supplies a
ranking, and the compound ending law applies to the actual choices. -/
theorem Compound.guarantees_done (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) (block : BlockCertificate)
    (choices : CompoundChoices (compoundOperators cmp.rest))
    (count : children.length = cmp.rest.length + 1)
    (window : (q.bindWindow ctx.parameters).isSome)
    (done_ : ∀ o ∈ children, RunEnd.done.Guarantees o) :
    RunEnd.done.Guarantees (cmp.runOccurrences ctx q outer children block choices) := by
  obtain ⟨bound, binds⟩ := Option.isSome_iff_exists.mp window
  simp only [Compound.runOccurrences, count, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    pure, RunEnd.Guarantees, Option.some.injEq, exists_eq_left', Bool.and_eq_true]
  rintro ⟨⟨allValid, _⟩, _⟩
  have good (o) (mem : o ∈ children) :
      ∃ r, o = some r ∧ r.ending = .done ∧ r.hasRanking = true := by
    obtain ⟨r, rfl, law⟩ := done_ o mem
    have v := List.all_eq_true.mp allValid _ (List.mem_map_of_mem (f :=
      fun x : Option NestedResult => x.getD { ending := .may }) mem)
    exact ⟨r, rfl, (law v).1, (law v).2 rfl⟩
  constructor
  · refine Compound.ending_done _ _ _ (bound := bound) ?_ ?_ _
    · exact binds
    intro i mem
    have hi : i < children.length := by
      simp only [Compound.terms_eq, List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | ⟨step, inside, rfl⟩
      · simp [count]
      have h := mem_numberTerms_lt (compoundOperators cmp.rest) 1 step inside
      simpa [compoundOperators_length, count, Nat.add_comm] using h
    obtain ⟨r, hr, ended, _⟩ := good _ (List.getElem_mem (l := children) hi)
    simp [List.getElem?_map, List.getElem?_eq_getElem hi, hr, ended]
  · simp [binds, List.all_eq_true]
    intro o mem
    obtain ⟨r, rfl, _, ranked⟩ := good _ mem
    exact ranked

set_option maxHeartbeats 800000 in
/-- For a two-operand compound, suppose the first operand guarantees its given ending.
If the left-error test answers, the compound run guarantees that ending for every choice
of the block, operator and second operand. In each operator case the compound either
binds the window or reads the left operand before the right side can contribute. -/
theorem Compound.leftError_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (op : CompoundOperator) (index : Nat) (terms : cmp.rest = [(op,index)])
    (outer : List Value) (left right : Option NestedResult) (e le : RunEnd)
    (known : le.Guarantees left) (ans : op.leftError q ctx le = some e)
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest)) :
    e.Guarantees (cmp.runOccurrences ctx q outer [left,right] block choices) := by
  obtain ⟨l,rfl,h⟩ := known
  rcases cmp with ⟨first,rest,cols⟩
  change rest = _ at terms
  subst rest
  simp only [Compound.runOccurrences, List.length_cons, List.length_nil, Nat.reduceAdd,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, RunEnd.Guarantees,
    Option.some.injEq, exists_eq_left', Bool.and_eq_true]
  rintro ⟨⟨valid, _⟩, _⟩
  have ends := (h (by simpa using (List.all_eq_true.mp valid _ (List.mem_cons_self ..)))).1
  clear h
  cases op <;> cases order : q.orderBy.isEmpty <;>
    cases binds : q.bindWindow ctx.parameters <;> cases le <;>
    simp [CompoundOperator.leftError, order, binds, RunEnd.direct, RunEnd.intoTable] at ans <;>
    (try split at ans) <;> (try contradiction) <;>
    (try simp only [Option.some.injEq] at ans) <;>
    first | subst e | obtain ⟨test, rfl⟩ := ans
  all_goals simp [Compound.ending, order, binds, ends, chainEnd, stepEnd,
    fillSteps, numberTerms, compoundOperators, directTerms, RunEnd.intoTable, RunEnd.direct]
  all_goals simp_all
/-- If the left-operand test answers for a list of operand summaries, its answer holds
for the compound run when the child count agrees and every definite summary guarantees
its child result. The test only reads the left summary of a two-term compound. -/
theorem Compound.twoTermError_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (summaries : List (Option RunEnd))
    (results : List (Option NestedResult)) (count : summaries.length = results.length)
    (guaranteed : ∀ (i : Nat) (e : RunEnd), (summaries[i]?).join = some e → e ≠ .may →
      e.Guarantees ((results[i]?).join))
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest))
    {e : RunEnd} (answered : cmp.twoTermError ctx q summaries = some e) :
    e.Guarantees (cmp.runOccurrences ctx q outer results block choices) := by
  unfold twoTermError at answered
  split at answered <;> try contradiction
  rename_i op ix terms
  split at answered <;> try contradiction
  rename_i le rightSummary
  cases results with
  | nil => simp at count
  | cons left rest =>
    cases rest with
    | nil => simp at count
    | cons right more =>
      cases more with
      | cons _ _ => simp at count
      | nil =>
        simp only [guard] at answered
        split at answered <;> try contradiction
        rename_i known
        exact cmp.leftError_guarantees ctx q op ix terms outer left right e le
          (guaranteed 0 le rfl (by simpa using known)) answered block choices

end Belay.Sqlite.Model.Resolved
