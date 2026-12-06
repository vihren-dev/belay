import Belay.Sqlite.Model.Schema.Dispatch.NestedRun
import Belay.Sqlite.Model.Queries.Steps.CompoundRelation

set_option doc.verso true

/-! Each default choice is valid on the actual inputs at its occurrence. -/

namespace Belay.Sqlite.Model.Resolved

/-- For any term list and initial left rows, all input-order operator choices pass the
validity check. Induction uses the default-choice law for each pair of operands. -/
theorem combinedRows_valid_sample {β : Type} (cols : List Collation)
    (read : β → List (List Value)) (terms : List (CompoundOperator × β))
    (rows : List (List Value)) :
    (combinedRows cols read CompoundOperator.validChoice terms
      (CompoundChoices.sample _) (rows, true)).2 = true := by
  induction terms generalizing rows with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨op, i⟩ := term
    simpa [combinedRows, CompoundChoices.foldl, CompoundChoices.sample, compoundOperators]
      using ih (op.combine cols rows (read i))

/-- If every available child has valid choices, the default choices of a compound pass
whenever the compound has a result. An absent result requires nothing.
The fold checks input-order choices, and the block has no group or tie entries. -/
theorem Compound.valid_runOccurrences_sample (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult))
    (valid : ∀ r ∈ children, r.all (·.valid) = true) :
    (cmp.runOccurrences ctx q outer children {} (CompoundChoices.sample _)).all (·.valid) =
      true := by
  unfold runOccurrences
  split
  · rfl
  · have transport {a b : List CompoundOperator} (h : a = b) :
        (h ▸ CompoundChoices.sample a : CompoundChoices b) = CompoundChoices.sample b := by
      cases h
      rfl
    have good : (children.map (·.getD { ending := .may })).all NestedResult.valid = true := by
      simp only [List.all_map, List.all_eq_true]
      intro x mem
      specialize valid x mem
      cases x <;> exact valid
    simp [transport, combinedRows_valid_sample, good]


/-- The default block choices pass on every available result when all child choices pass.
Skipped children impose no requirement. On a reached source, the block has no entries to check. -/
theorem Query.valid_runBlockOccurrences_sample (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (seed : SourceRows)
    (children : Unit → List (Query × Option NestedResult))
    (valid : ((children ()).all fun (_, r) => r.all (·.valid)) = true) :
    (q.runBlockOccurrences ctx db initial seed {} children).all (·.valid) = true := by
  unfold runBlockOccurrences
  simp only [bind, Option.bind, pure, valid]
  repeat' first | rfl | split
  all_goals cases ‹Except RunEnd SourceRows› <;> rfl

/-- Each available result at this level has valid local and descendant choices. A missing
result imposes no requirement. -/
def Occurrences.Valid (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (c : tree.Cert) (outer : Option (List Value) := none) : Prop :=
  ∀ r ∈ tree.run ctx db initial c outer, ∀ x ∈ r, x.valid = true

/-- For every forest and certificate, the Boolean check succeeds exactly when each available
result passes. Unfold the two universal checks over the list and the optional result. -/
theorem Occurrences.valid_iff (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (c : tree.Cert) (outer : Option (List Value)) :
    tree.valid ctx db initial c outer = true ↔ tree.Valid ctx db initial c outer := by
  simp [valid, Valid, Option.all_eq_true]

/-- Every sample certificate passes on every input. Induction applies the block or compound
default-choice law after checking the children, then checks the remaining siblings. -/
theorem Occurrences.valid_sample (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (outer : Option (List Value)) :
    tree.valid ctx db initial tree.sample outer = true := by
  induction tree generalizing outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    simp only [valid, run, sample, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, siblings outer⟩
    split
    · apply Query.valid_runBlockOccurrences_sample
      simp only [List.all_eq_true, Prod.forall]
      intro child r mem
      exact List.all_eq_true.mp (children _) _ (List.of_mem_zip mem).2
    · rename_i cmp h
      cases q
      cases h
      apply Compound.valid_runOccurrences_sample
      exact List.all_eq_true.mp (children _)

end Belay.Sqlite.Model.Resolved
