module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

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
for either read policy whenever the compound has a result. An absent result requires nothing.
The fold checks input-order choices, and the block has no group or tie entries. -/
theorem Compound.valid_runOccurrences_sample (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult))
    (valid : ∀ r ∈ children, r.all (·.valid) = true) (tableReads : Bool := false) :
    (cmp.runOccurrences ctx q outer children {} (CompoundChoices.sample _) tableReads).all
      (·.valid) = true := by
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
Skipped children impose no requirement. For either read policy, a reached block checks no entries. -/
theorem Query.valid_runBlockOccurrences_sample (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (seed : SourceRows)
    (children : Unit → List (Query × Option NestedResult))
    (valid : ((children ()).all fun (_, r) => r.all (·.valid)) = true)
    (tableReads : Bool := false) :
    (q.runBlockOccurrences ctx db initial seed {} children tableReads).all (·.valid) = true := by
  unfold runBlockOccurrences
  simp only [bind, Option.bind, pure, valid]
  repeat' first | rfl | split
  all_goals cases ‹Except RunEnd SourceRows› <;> rfl

/-- For each result of {name}`Occurrences.run` at the supplied depth contexts, each
available value has valid local and descendant choices. A missing result imposes no requirement. -/
def Occurrences.Valid (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (c : tree.Cert) (outer : Option (List Value) := none)
    (below : Option (List EvalContext) := none) : Prop :=
  ∀ r ∈ tree.run ctx db initial c outer below, ∀ x ∈ r, x.valid = true

/-- For every forest, certificate, seed and stack of contexts, {name}`Occurrences.valid`
succeeds exactly when {name}`Occurrences.Valid` holds. Unfold both checks on the result list. -/
theorem Occurrences.valid_iff (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (c : tree.Cert) (outer : Option (List Value))
    (below : Option (List EvalContext) := none) :
    tree.valid ctx db initial c outer below = true ↔ tree.Valid ctx db initial c outer below := by
  simp [valid, Valid, Option.all_eq_true]

/-- The sample passes on every seed and stack of contexts. Induct on the forest. At an
exhausted depth the children supply valid empty results. Otherwise apply the induction
hypothesis at the child context, then the block or compound sample law and the sibling law. -/
theorem Occurrences.valid_sample (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (outer : Option (List Value))
    (below : Option (List EvalContext) := none) :
    tree.valid ctx db initial tree.sample outer below = true := by
  induction tree generalizing ctx outer below with
  | nil => rfl
  | cons q cs ss children siblings =>
    simp only [valid, run, sample, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, siblings ..⟩
    have inputs (cells : List Value) :
        (match below with
         | none => cs.run ctx db initial cs.sample (some cells)
         | some [] => cs.queries.map fun _ => some ({} : NestedResult)
         | some (next :: rest) => cs.run next db initial cs.sample (some cells) (some rest)
        ).all (Option.all NestedResult.valid) = true := by
      cases below with
      | none => exact children ..
      | some stack =>
        cases stack with
        | nil => simp
        | cons next rest => exact children ..
    split
    · apply Query.valid_runBlockOccurrences_sample
      simp only [List.all_eq_true, Prod.forall]
      intro child r mem
      exact List.all_eq_true.mp (inputs _) _ (List.of_mem_zip mem).2
    · rename_i cmp h
      cases q
      cases h
      apply Compound.valid_runOccurrences_sample
      exact List.all_eq_true.mp (inputs _)

end Belay.Sqlite.Model.Resolved
