import Belay.Sqlite.Claims.ViewBind

set_option doc.verso true

namespace Belay.Sqlite

/-- Full projected prefixes compose with full projected continuations when every
returning first-prefix branch reaches the continuation domain on its RAW context.
The right prefix may have a different hidden trace. Its equal execution inputs
permit transport of a proved tail comparison, without asserting the raw predicate
on that different trace. Stopped prefixes skip both tails. Proof sketch: use raw
ReturnsIn for branch tails, match prefixes, and cancel prior traces. -/
theorem Sql.View.EquivOn.bind {α β : Type} {first second : Sql α}
    {left : View first} {right : View second} {next other : α → Sql β}
    {later : ∀ value, View (next value)} {last : ∀ value, View (other value)}
    {pre : ExecutionContext → Prop} {post : α → ExecutionContext → Prop}
    (prefixes : EquivOn pre left right)
    (tails : ∀ value, EquivOn (post value) (later value) (last value))
    (reaches : first.ReturnsIn pre post) : EquivOn pre (left.bind next later) (right.bind other last) := by
  intro state entry
  have same := prefixes state entry
  have forward beforeRun branch value returned := tails value _ (reaches state entry beforeRun branch value returned)
  have reverse : ∀ beforeRun, second.Branch state.clock state.index state.connection beforeRun →
      ∀ value, beforeRun.value = some value → (last value).EquivAt (later value) (state.finish beforeRun) := by
    intro two after value returned
    obtain ⟨one, before, equal⟩ := ((observationProfile_eq_iff.mp same) _).mpr ⟨two, after, rfl⟩
    have values := congrArg Prod.fst equal
    obtain ⟨_, connections, steps⟩ := (fullObservation_eq_iff _ _ _ _ _).mp equal
    have compared := EquivAt.with_outputs (forward one before value (values.trans returned)).symm
      (state.outputs ++ two.outputs) (state.replies ++ two.replies)
    simpa only [ExecutionContext.finish, connections, steps] using compared
  apply observationProfile_eq_iff.mpr
  intro observed
  constructor
  · rintro ⟨result, branch, seen⟩
    obtain ⟨matched, permitted, equal⟩ := same.bind_branch next other later last forward branch
    exact ⟨matched, permitted, equal.trans seen⟩
  · rintro ⟨result, branch, seen⟩
    obtain ⟨matched, permitted, equal⟩ := EquivAt.bind_branch same.symm other next last later reverse branch
    exact ⟨matched, permitted, equal.trans seen⟩

/-- Unrestricted full projected comparisons compose with value-dependent continuation
views at every context. Proof sketch: use the restricted rule with true domains.
Weak prefix comparison does not supply this law. -/
theorem Sql.View.Equiv.bind {α β : Type} {first second : Sql α}
    {left : View first} {right : View second} {next other : α → Sql β}
    {later : ∀ value, View (next value)} {last : ∀ value, View (other value)}
    (prefixes : Equiv left right) (tails : ∀ value, Equiv (later value) (last value)) :
    Equiv (left.bind next later) (right.bind other last) := by
  have composed := EquivOn.bind (pre := fun _ => True) (post := fun _ _ => True)
    (fun state _ => prefixes state) (fun value state _ => tails value state)
    (fun _ _ _ _ _ _ => True.intro)
  exact fun state => composed state True.intro

end Belay.Sqlite
