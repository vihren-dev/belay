module

public import Belay.Sqlite.Model.Execution.Dispatch.RowDelivery
public import Belay.Core.Symbolic
public import Belay.Sqlite.Model.Bags
import Belay.Sqlite.Model.Execution.Claims.QueryOutputLaws
public import Belay.Sqlite.Model.Execution.Claims.OutputModel
import all Belay.Sqlite.Model.Execution.Claims.OutputModel
import all Belay.Sqlite.Model.Execution.Dispatch.RowDelivery

public section

set_option doc.verso true

/-! Show that a compact delivery preserves every matching successor
and enough replies to determine diversity before filtering. -/

namespace Belay.Sqlite.Model.RowDelivery

open Belay.Core.Symbolic

variable {α S : Type} [DecidableEq α]

/-- For every projection, stop, requested delivery, fixed successor
and ranking, {name}`examples` satisfies {name}`Representatives` for
{name}`observe` on all arrangements paired with that successor.
This includes a zero limit and observations with the wrong DONE flag.
Proof sketch: every arrangement has the sample length. Adding that
length's exhaustion flag is injective on projected prefixes. -/
theorem examples_correct (project : ResultRow → α) (stop : Option Nat)
    (wanted : RowDelivery α) (s : S) (r : Bags.Ranked ResultRow) :
    Representatives wanted (fun p => p ∈ examples project stop wanted s r)
      ((fun xs => (observe project stop xs, s)) <$> r.arrange) := by
  let tag := fun ys : List α => RowDelivery.mk ys (stop.all ((sampleRows r).length < ·))
  have base := Bags.Ranked.prefixExamples_map_representatives project (arrange_sampleRows r)
    (stop.getD (sampleRows r).length) wanted.rows s
  have rep := base.map_list tag id (fun _ _ h => congrArg rows h)
    (wantedB := wanted) (fun _ h => congrArg rows h)
  rw [List.map_map, Functor.map_map] at rep
  have eq : ((fun xs => (observe project stop xs, s)) <$> r.arrange) =
      ((fun xs => (tag ((xs.map project).take (stop.getD (sampleRows r).length)), s))
        <$> r.arrange) := by
    funext p
    rw [ND.map_apply, ND.map_apply]
    apply propext
    apply exists_congr
    intro xs
    apply and_congr_right
    intro valid
    have length := (Bags.Ranked.card_toBag_of_arrange valid).symm.trans
      (Bags.Ranked.card_toBag_of_arrange (arrange_sampleRows r))
    simp only [observe, length, tag]
  rw [eq]
  exact rep

/-- For every statement predicate, projection, stop, requested delivery,
fixed successor and list of alternatives, {name}`choices` satisfies
{name}`Representatives` for {name}`observe` over exactly the rows
admitted by {name}`Output.Permits` for {name}`Output.oneOf`. An
empty choice contributes no pairs. Proof sketch: each permitted sequence
belongs to some listed ranking. Combine {name}`examples_correct` over
the same list, preserving that ranking when lifting each witness. -/
theorem choices_correct (permits : Bags.Ranked ResultRow → Prop)
    (project : ResultRow → α) (stop : Option Nat)
    (wanted : RowDelivery α) (s : S) (rs : List (Bags.Ranked ResultRow)) :
    Representatives wanted (fun p => p ∈ choices project stop wanted s rs)
      ((fun xs => (observe project stop xs, s)) <$>
        (Output.Permits permits (.oneOf rs) : ND (List ResultRow))) := by
  let src : ND (Bags.Ranked ResultRow) := fun r => r ∈ rs
  let f := fun xs => (observe project stop xs, s)
  have rep := Representatives.bind src
    (selected := fun r p => p ∈ examples project stop wanted s r)
    (runs := fun r => f <$> r.arrange) (fun r _ => examples_correct project stop wanted s r)
  have left : (fun p => p ∈ choices project stop wanted s rs : ND (RowDelivery α × S)) =
      (src >>= fun r => (fun p => p ∈ examples project stop wanted s r : ND (RowDelivery α × S))) := by
    funext p
    exact propext List.mem_flatMap
  have right : (f <$> (Output.Permits permits (.oneOf rs) : ND (List ResultRow))) =
      (src >>= fun r => f <$> r.arrange) := by
    funext p
    apply propext
    constructor
    · rintro ⟨xs, ⟨r, mem, valid⟩, eq⟩
      exact ⟨r, mem, xs, valid, eq⟩
    · rintro ⟨r, mem, xs, valid, eq⟩
      exact ⟨xs, ⟨r, mem, valid⟩, eq⟩
  rw [left, right]
  exact rep

end Belay.Sqlite.Model.RowDelivery
