module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import Belay.Sqlite.Model.Bags.DistinctLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Eval.GroupPartitionLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Steps.BlockRelationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLaws
import all Belay.Sqlite.Model.Query.Steps.GroupLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! A selected derivation can combine finite sets of required reads. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Some finite list of keys suffices for the property. Each comparison that agrees at
all those keys satisfies the property. For a constant truth, use the empty list. -/
def FiniteDemand {κ ι : Type} (agree : κ → ι → Prop) (property : ι → Prop) : Prop :=
  ∃ keys : List κ, ∀ i, (∀ k ∈ keys, agree k i) → property i

namespace FiniteDemand
variable {κ ι α β : Type} {agree : κ → ι → Prop}

/-- A property that holds at every comparison needs no keys. -/
theorem always {P : ι → Prop} (p : ∀ i, P i) : FiniteDemand agree P :=
  ⟨[], fun i _ => p i⟩

/-- A pointwise consequence uses the same keys as its premise. -/
theorem imp {P Q : ι → Prop} (p : FiniteDemand agree P) (h : ∀ i, P i → Q i) :
    FiniteDemand agree Q := by
  obtain ⟨ks, good⟩ := p
  exact ⟨ks, fun i ha => h i (good i ha)⟩

/-- Two properties hold together on the concatenation of their finite lists of keys. -/
theorem both {P Q : ι → Prop} (p : FiniteDemand agree P) (q : FiniteDemand agree Q) :
    FiniteDemand agree fun i => P i ∧ Q i := by
  obtain ⟨xs, px⟩ := p
  obtain ⟨ys, qy⟩ := q
  exact ⟨xs ++ ys, fun i h => ⟨px i fun k hk => h k (List.mem_append_left _ hk),
    qy i fun k hk => h k (List.mem_append_right _ hk)⟩⟩

/-- Agreement at a single key needs just that key. -/
theorem key (k : κ) : FiniteDemand agree (agree k) :=
  ⟨[k], fun _ h => h k (List.mem_singleton_self _)⟩

/-- All members of a finite list can impose their own demand. Induct on the list and
concatenate the keys of the head and tail. The empty list requires nothing. -/
theorem all (xs : List α) {P : α → ι → Prop}
    (each : ∀ x ∈ xs, FiniteDemand agree (P x)) :
    FiniteDemand agree fun i => ∀ x ∈ xs, P x i := by
  induction xs with
  | nil => exact always (by simp)
  | cons x xs ih =>
    apply ((each x (by simp)).both (ih fun y hy => each y (by simp [hy]))).imp
    intro i h
    simpa using h

/-- All the choices in a permitted list selection use a finite union of demands.
Take the witnesses from each bind in order. -/
theorem select (xs : List α) {f : α → ND β} {g : ι → α → ND β}
    (each : ∀ x ∈ xs, ∀ y, f x y → FiniteDemand agree fun i => g i x y)
    {ys : List β} (sel : (xs.mapM f : ND _) ys) :
    FiniteDemand agree fun i => (xs.mapM (g i) : ND _) ys := by
  induction xs generalizing ys with
  | nil => exact always fun _ => sel
  | cons x xs ih =>
    obtain ⟨y, tail, rfl, head, rest⟩ := (select_cons_iff ..).mp sel
    apply ((each x (by simp) y head).both (ih (fun z hz => each z (by simp [hz])) rest)).imp
    exact fun _ h => (select_cons_iff ..).mpr ⟨_, _, rfl, h.1, h.2⟩

/-- A permitted bag traversal uses the finite demands of one selected list of members.
Choose the lists in the definition and apply the list selection law. -/
theorem traverse (b : Bag α) {f : α → ND β} {g : ι → α → ND β}
    (each : ∀ x ∈ b, ∀ y, f x y → FiniteDemand agree fun i => g i x y)
    {out : Bag β} (sel : b.traverse f out) :
    FiniteDemand agree fun i => b.traverse (g i) out := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  rw [Bag.traverse_ofList] at sel
  obtain ⟨ys, selected, rfl⟩ := sel
  apply (select xs (fun x mem => each x mem) selected).imp
  exact fun _ h => Bag.traverse_sample _ h

/-- The result of a fold is preserved if every step at fixed inputs can be preserved.
The accumulator may depend on earlier reads. Keep those reads before the next step. -/
theorem fold {f : β → α → β} {g : ι → β → α → β}
    (step : ∀ b x, FiniteDemand agree fun i => f b x = g i b x) (xs : List α) (init : β) :
    FiniteDemand agree fun i => xs.foldl f init = xs.foldl (g i) init := by
  induction xs generalizing init with
  | nil => exact always fun _ => rfl
  | cons x xs ih =>
    apply ((step init x).both (ih (f init x))).imp
    intro i h
    simpa only [List.foldl_cons, ← h.1] using h.2

/-- All members of a bag impose only finitely many demands. Take any list whose bag
equals the given bag and use the finite-list law. -/
theorem bag (b : Bag α) {P : α → ι → Prop} (each : ∀ x ∈ b, FiniteDemand agree (P x)) :
    FiniteDemand agree fun i => ∀ x ∈ b, P x i := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  exact all xs each

end FiniteDemand

/-! Finite read sets preserve selected groups and block rankings. -/

variable {ι κ α β : Type} {R : κ → ι → Prop}

/-- The grouping relation on a fixed bag requires finitely many comparisons when
each pair comparison has a finite demand. Preserve the fold that selects class heads
and the filter of each selected head. -/
theorem FiniteDemand.groupBy (b : Bag α) (f : α → α → Bool) (g : ι → α → α → Bool)
    (ef : Equivalence fun x y => f x y = true)
    (eg : ∀ i, Equivalence fun x y => g i x y = true)
    (pair : ∀ x y, FiniteDemand R fun i => f x y = g i x y) :
    FiniteDemand R fun i => b.groupBy f ef = b.groupBy (g i) (eg i) := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  let retain (same : α → α → Bool) (acc : List α) (x : α) :=
    if acc.any (same · x) then acc else acc ++ [x]
  have step (acc : List α) (x : α) : FiniteDemand R fun i =>
      retain f acc x = retain (g i) acc x := by
    apply (all acc (fun y _ => pair y x)).imp
    intro i h
    have hits : acc.any (f · x) = acc.any (g i · x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨y, hy, hit⟩ <;> exact ⟨y, hy, by simpa [← h y hy] using hit⟩
    simp only [retain, hits]
  have heads := fold step xs []
  let hs := Bag.firstOfEach f xs
  have members (x : α) := all xs (fun y _ => pair x y)
  apply (heads.both (all hs fun x _ => members x)).imp
  intro i h
  simp only [Bag.groupBy_ofList]
  have headsEq : hs = Bag.firstOfEach (g i) xs := by
    simpa only [hs, Bag.firstOfEach_eq, retain] using h.1
  rw [← headsEq]
  apply congrArg Bag.ofList
  apply List.map_congr_left
  intro x hx
  exact congrArg Bag.ofList (List.filter_congr (h.2 x hx))

variable {a : EvalContext} {other : ι → EvalContext}
variable (keep : ∀ row, FiniteDemand R fun i => a.AgreesAt (other i) row)

include keep in
/-- If agreement on each row has finite demand, a ranking permitted by the first
block meaning remains permitted under agreement on finitely many reads. For an aggregate, keep
each grouping comparison and the reads of the selected groups.
DISTINCT, sorting and the window read the resulting records. -/
theorem Query.demand_blockMeaning (q : Query) (b : Bag (List Value)) {rank}
    (sel : q.blockMeaning a b rank) :
    FiniteDemand R fun i => q.blockMeaning (other i) b rank := by
  let filtered := b.filter (wherePasses a q)
  have wf : FiniteDemand R fun i => filtered = b.filter (wherePasses (other i) q) := by
    apply (FiniteDemand.bag b fun row _ => keep row).imp
    intro i h
    apply Bag.filter_congr_mem
    intro x hx
    cases hf : q.filter <;> simp [wherePasses, hf, ((h x hx).eval _).1]
  obtain ⟨found, records, tail⟩ := sel
  change q.recordsMeaning a filtered found at records
  have replay : FiniteDemand R fun i => q.recordsMeaning (other i) filtered found := by
    unfold recordsMeaning at records ⊢
    split at records
    · rename_i agg
      obtain ⟨groups, selected, parts, built, rfl⟩ := records
      have stable : FiniteDemand R fun i => groupsMeaning (other i) q filtered groups := by
        unfold groupsMeaning at selected ⊢
        split at selected
        · exact FiniteDemand.always fun _ => by simpa [*] using selected
        · rename_i grouped
          have pair (x y : List Value) := ((keep x).both (keep y)).imp fun i h =>
            (show sameGroup a q.groupBy x y = sameGroup (other i) q.groupBy x y by
              simp only [sameGroup, fun e => (h.1.eval e).1, fun e => (h.2.eval e).1])
          have eq := FiniteDemand.groupBy filtered _ _ (sameGroup_equivalence a q.groupBy)
            (fun i => sameGroup_equivalence (other i) q.groupBy) pair
          exact eq.imp fun i hi => by simpa [grouped, ← hi] using selected
      have parts := FiniteDemand.traverse groups
        (g := fun i group => q.groupMeaning (other i) group)
        (fun group _ out ok => ((keep []).both (FiniteDemand.bag group fun r _ => keep r)).imp
          fun i h => (q.groupMeaning_congr group h.2 h.1 ▸ ok)) built
      exact (stable.both parts).imp fun i h => by
        simp only [agg, ↓reduceIte]
        exact ⟨_, h.1, _, h.2, rfl⟩
    · rename_i agg
      apply (FiniteDemand.bag filtered fun r _ => keep r).imp
      intro i h
      simp only [agg]
      change found = filtered.map _ at records ⊢
      rw [records]
      apply Bag.map_congr_mem
      intro r hr
      have here := h r hr
      have calls (call : Aggregate) : call.eval a [r] = call.eval (other i) [r] :=
        call.eval_agrees _ _ (by simpa using here)
      simp only [rowRecord, calls, fun e => (here.eval e).1]
  exact (wf.both replay).imp fun i h => ⟨found, h.1 ▸ h.2, tail⟩

/-! A source join uses the reads on finitely many candidate rows. -/

/-- A bag join that maps each row to a bag needs equal images only on its members.
Compare the mapped lists before the fold. -/
theorem _root_.Belay.Sqlite.Model.Bags.Bag.flatMap_congr_mem {α β} (b : Bag α)
    {f g : α → Bag β} (eq : ∀ x ∈ b, f x = g x) : b.flatMap f = b.flatMap g := by
  obtain ⟨xs, rfl⟩ := Bag.exists_ofList b
  simp only [Bag.flatMap_ofList, List.map_congr_left eq]

/-- For one left row, the matched candidates depend only on reads on that row joined
with each candidate. Compare the candidate filters. -/
private theorem matches_eq {a b : EvalContext} (j : QuerySource) (l : List Value)
    (rs : Bag (List Value)) (eq : ∀ r ∈ rs, a.AgreesAt b (l ++ r)) :
    joinMatchesBag a l j rs = joinMatchesBag b l j rs := by
  unfold joinMatchesBag
  congr 1
  apply Bag.filter_congr_mem
  intro r hr
  simp only [QuerySource.matches, fun e => ((eq r hr).eval e).1]

/-- One joined left row depends only on the candidate comparisons. Padding an
unmatched left row uses only its width. -/
private theorem row_eq {a b : EvalContext} (j : QuerySource) (w : Nat) (l : List Value)
    (rs : Bag (List Value)) (eq : ∀ r ∈ rs, a.AgreesAt b (l ++ r)) :
    joinRowBag a j w rs l = joinRowBag b j w rs l := by
  simp only [joinRowBag, matches_eq j l rs eq]

include keep in
/-- If agreement on each row has finite demand, agreement on finitely many reads
preserves the joined candidate bags. Keep every pair of a left row and
a candidate. This covers unmatched right rows as well as matched rows. -/
theorem SourceBag.demand_joinCandidates (s : SourceBag) (j : QuerySource) (w : Nat)
    (rs : Bag (List Value)) : FiniteDemand R fun i =>
      s.joinCandidates a j w rs = s.joinCandidates (other i) j w rs := by
  apply (FiniteDemand.bag s.rows fun l _ =>
    FiniteDemand.bag rs fun r _ => keep (l ++ r)).imp
  intro i pairs
  have left := s.rows.flatMap_congr_mem (fun l hl => row_eq j w l rs (pairs l hl))
  have right : unmatchedRightBag a s.rows j rs = unmatchedRightBag (other i) s.rows j rs := by
    apply Bag.filter_congr_mem
    intro r hr
    have eq := s.rows.filter_congr_mem (f := fun l => j.matches a (l ++ r))
      (g := fun l => j.matches (other i) (l ++ r)) fun l hl => by
        simp only [QuerySource.matches, fun e => ((pairs l hl r hr).eval e).1]
    simp only [eq]
  simp only [joinCandidates, joinRowsBag, left, right]

include keep in
/-- A table function evaluates its arguments on each left row before its join tests.
Keep those reads, then the joined reads for the candidates those arguments produce.
This also preserves the fault when a table function fails. -/
private theorem each_eq (s : SourceBag) (j : QuerySource) (json : Expr) (path : Option Expr)
    (shape : j.source = .each json path) (db : Database) (initial : Option Database) :
    FiniteDemand R fun i => j.joinBag a db initial s = j.joinBag (other i) db initial s := by
  let cs := fun r => Bag.ofList (eachCandidates a json path r)
  apply (FiniteDemand.bag s.rows fun l _ => (keep l).both
    (FiniteDemand.bag (cs l) fun r _ => keep (l ++ r))).imp
  intro i pairs
  have inputs {l} (hl : l ∈ s.rows) (e : Expr) := ((pairs l hl).1.eval e).1
  have good (l) (hl : l ∈ s.rows) :
      eachFails a json path l = eachFails (other i) json path l := by
    simp only [eachFails, inputs hl]
  have joined := s.rows.flatMap_congr_mem (f := fun l => joinRowBag a j eachWidth (cs l) l)
    (g := fun l => joinRowBag (other i) j eachWidth
      (Bag.ofList (eachCandidates (other i) json path l)) l) fun l hl => by
        rw [row_eq j eachWidth l (cs l) (pairs l hl).2]
        simp only [cs, eachCandidates, inputs hl]
  simp only [QuerySource.joinBag, shape, joined, s.rows.filter_congr_mem good, cs] at *

include keep in
/-- If agreement on each row has finite demand, agreement on finitely many reads
preserves the optional joined state for every source. A derived source needs no reads.
Tables and pragmas fix their candidate bags. A table function uses its finite argument and
candidate reads. A missing source stays absent. -/
theorem QuerySource.demand_joinBag (j : QuerySource) (db : Database) (initial : Option Database)
    (s : SourceBag) : FiniteDemand R fun i => j.joinBag a db initial s =
      j.joinBag (other i) db initial s := by
  cases h : j.source with
  | subquery => exact FiniteDemand.always fun _ => by simp [joinBag, h]
  | each json path => exact each_eq keep s j json path h db initial
  | table pos =>
    cases t : db.table pos with
    | none => exact FiniteDemand.always fun _ => by simp [joinBag, h, t]
    | some table =>
      apply (s.demand_joinCandidates keep j table.shape.columns.length
        (Bag.ofList (table.rows.map Row.values))).imp
      intro i eq
      simp only [joinBag, h, t, Option.map_some, eq]
  | rowidTable pos =>
    cases t : db.table pos with
    | none => exact FiniteDemand.always fun _ => by simp [joinBag, h, t]
    | some table =>
      apply (s.demand_joinCandidates keep j (table.shape.columns.length + 1)
        (Bag.ofList (table.rows.map fun r => r.values ++ [.integer r.rowid]))).imp
      intro i eq
      simp only [joinBag, h, t, Option.map_some, eq]
  | initialTable pos =>
    cases t : initial.bind (·.table pos) with
    | none => exact FiniteDemand.always fun _ => by simp [joinBag, h, t]
    | some table =>
      apply (s.demand_joinCandidates keep j table.shape.columns.length
        (Bag.ofList (table.rows.map Row.values))).imp
      intro i eq
      simp only [joinBag, h, t, Option.map_some, eq]
  | pragma p =>
    cases t : p.rowsOn db with
    | none => exact FiniteDemand.always fun _ => by simp [joinBag, h, t]
    | some rows =>
      apply (s.demand_joinCandidates keep j p.width (Bag.ofList rows)).imp
      intro i eq
      simp only [joinBag, h, t, Option.map_some, eq]

end Belay.Sqlite.Model.Resolved
