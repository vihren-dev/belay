module

import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
import all Belay.Sqlite.Model.Query.Steps.JoinBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.FiniteDemandLaws
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! A source join uses the reads on finitely many candidate rows. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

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

variable {ι κ : Type} {R : κ → ι → Prop} {a : EvalContext} {other : ι → EvalContext}
variable (keep : ∀ row, FiniteDemand R fun i => a.AgreesAt (other i) row)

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
