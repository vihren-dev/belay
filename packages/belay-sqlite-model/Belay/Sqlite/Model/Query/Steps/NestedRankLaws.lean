module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleResultsLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! A window certificate represents the rankings of any selected record bag. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- Rank the records, select a window within the tie groups and project their visible cells.
Use the full records so that hidden sort keys survive through the window. -/
def Query.rankWindowMeaning (q : Query) (records : Bag Record) : ND (Ranked (List Value)) := do
  let ranked ← Ranked.rank q.recordOrder records
  Ranked.map Prod.fst <$> ranked.window q.offset q.limit

/-- For every list of records the ranking obtained with any tie entries is permitted. A
nonmatching entry has no effect. Every chosen group is a permutation of the original group. -/
theorem Query.rankWindow_groups (q : Query) (rs : List Record) (c : BlockCertificate) :
    q.rankWindowMeaning (Bag.ofList rs) ((q.windowGroups rs c).map Bag.ofList) := by
  let gs := Ranked.rankLists q.recordOrder rs
  refine ⟨gs.map Bag.ofList, ?_, (Ranked.windowLists q.offset q.limit
    (Ranked.arrangeGroups c.ties gs)).map Bag.ofList, ?_, ?_⟩
  · rw [Ranked.rank_ofList _ q.recordOrder_total q.recordOrder_trans]
    rfl
  · exact (Ranked.window_iff ..).mpr ⟨_, Ranked.arrangeGroups_ofList .., rfl⟩
  · change (q.windowGroups rs c).map Bag.ofList = Ranked.map Prod.fst _
    simp [windowGroups, Ranked.map_groups, gs, Function.comp_def]

/-- Every ranking of a record list has a tie certificate that passes each permutation check
and gives that ranking. Distinct sorted groups have disjoint members, so each group finds
its own entry when the certificate is read. -/
theorem Query.exists_ties_of_rankWindow {q : Query} {rs : List Record} {r : Ranked (List Value)}
    (allowed : q.rankWindowMeaning (Bag.ofList rs) r) :
    ∃ c : BlockCertificate, c.groups = [] ∧ c.distinct = none ∧
      (c.ties.all fun xs => (Ranked.rankLists q.recordOrder rs).any (xs.isPerm ·)) = true ∧
      (q.windowGroups rs c).map Bag.ofList = r := by
  obtain ⟨rank, hr, w, hw, rfl⟩ := allowed
  rw [Ranked.rank_ofList _ q.recordOrder_total q.recordOrder_trans] at hr
  change rank = _ at hr
  subst rank
  obtain ⟨cs, same, rfl⟩ := (Ranked.window_iff ..).mp hw
  have lookup := Ranked.arrangeGroups_self _ cs (show ∀ g ∈ Ranked.rankLists q.recordOrder rs, g ≠ [] by
      rw [Ranked.rankLists_eq]
      exact Ranked.tieGroups_ne_nil _ _)
    (Ranked.rankLists_apart _ q.recordOrder_total q.recordOrder_trans rs) same
  change Ranked.arrangeGroups cs (Ranked.rankLists q.recordOrder rs) = cs at lookup
  refine ⟨{ ties := cs }, rfl, rfl, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro xs mem
    have inBags := List.mem_map_of_mem (f := Bag.ofList) mem
    rw [same] at inBags
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp inBags
    exact List.any_eq_true.mpr ⟨g, hg, List.isPerm_iff.mpr (Bag.ofList_eq_iff.mp eq.symm)⟩
  · simp [windowGroups, lookup, Ranked.map_groups, Function.comp_def]

/-! Each default choice is valid on the actual inputs at its occurrence. -/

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
