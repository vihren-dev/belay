import Belay.Sqlite.Model.Queries.Steps.NestedBlockReadiness
import Belay.Sqlite.Model.Queries.Evaluation.SelectCompoundRules

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- Each numbered step names an operand below the position after the last step. -/
private theorem mem_numberTerms_lt (ops : List CompoundOperator) (start : Nat)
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
      simp only [Compound.terms, List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | ⟨step, inside, rfl⟩
      · simp [count]
      have h := mem_numberTerms_lt (compoundOperators cmp.rest) 1 step inside
      have len {β : Type} (ts : List (CompoundOperator × β)) :
          (compoundOperators ts).length = ts.length := by
        induction ts with
        | nil => rfl
        | cons step rest ih => simpa [compoundOperators] using ih
      simpa [len, count, Nat.add_comm] using h
    obtain ⟨r, hr, ended, _⟩ := good _ (List.getElem_mem (l := children) hi)
    simp [List.getElem?_map, List.getElem?_eq_getElem hi, hr, ended]
  · simp [binds, List.all_eq_true]
    intro o mem
    obtain ⟨r, rfl, _, ranked⟩ := good _ mem
    exact ranked

end Belay.Sqlite.Model.Resolved
