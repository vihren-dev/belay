import BelayFoundations.Interpret
import BelayFoundations.Replay

set_option doc.verso true

/-! Carry batch guarantees to interrupted replay without changing the finder. -/

namespace BelayFoundations.Exec.Spec
open Interactive Search
variable {I J : Interface} {S Event : Type} {c : Contract (World I) (World J)}

/-- If an initially satisfiable batch refines a specification, every live end
represented for a valid world after replay is permitted at its projection,
for every budget schedule. This gives no coverage of other permitted ends.
Rewrite by {name}`replay_exact` and apply the batch proof. -/
theorem replay_refines (f : Finder c.valid) (step : Event → S → Program I (Option S))
    (schedule : List (Event × Nat)) {p : Program I (Option S)} {m : Spec J (Option S)}
    (sat : Sat c.valid []) (h : Refines c (batch step p (schedule.map Prod.fst)) m)
    (w : World I) (hw : c.valid w) (o : End (Option S)) (ho : live o)
    (seen : represents (replay f step (start p [] sat) schedule) w o) :
    m (c.environment w) o := by
  rw [← (replay_exact f step schedule (start_exact p sat) w hw o ho).mp seen]
  exact h w hw
end BelayFoundations.Exec.Spec
