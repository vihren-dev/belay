import BelayFoundations.Replay.Evidence
import BelayFoundations.Search
import BelayFoundations.History

set_option doc.verso true

/-! Extend interrupted observations while keeping the original world and start.
Compare each live path to running the full event prefix in one batch. -/

namespace BelayFoundations
namespace Interactive
open Exec Search
variable {I : Interface} {ok : World I → Prop} {S Event V : Type}

/-- Keep each path's world constraints and discard only definite mismatches. -/
def paths (s : Work ok (Option S)) :=
  s.todo ++ s.blocked ++ s.done.filterMap fun t =>
    match t.body with
    | .value none => none
    | .value (some v) => some (AtPath.mk t.hist t.sat (.ret (some v)))
    | .gap g => some (AtPath.mk t.hist t.sat (.gap g))

/-- For any live outcome, thawing terminal paths preserves support. Inspect terminal outcomes and discard only definite mismatches. -/
theorem paths_ok (s : Work ok (Option S)) (w : World I) (o : End (Option S)) (l : live o) :
    pending w o (paths s) ↔ represents s w o := by
  simp only [paths, pending, represents, List.mem_append, or_and_right, exists_or]
  rw [or_assoc]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨t,mt,ag,r⟩
    obtain ⟨u,mu,e⟩ := List.mem_filterMap.mp mt
    refine ⟨u,mu,?_⟩
    split at e
    · contradiction
    · rename_i v h
      cases e
      exact ⟨ag,h.trans r⟩
    · rename_i g h
      cases e
      exact ⟨ag,h.trans r⟩
  · rintro ⟨⟨h,sat,⟨(_|⟨v⟩)⟩|⟨g⟩⟩,mt,ag,rfl⟩
    · contradiction
    · exact ⟨_,List.mem_filterMap.mpr ⟨_,mt,rfl⟩,ag,rfl⟩
    · exact ⟨_,List.mem_filterMap.mpr ⟨_,mt,rfl⟩,ag,rfl⟩

/-- One observed event can reject a successor. Earlier rejection is absorbing. -/
def chain (next : S → Program I (Option S)) : Option S → Program I (Option S)
  | none => .ret none
  | some a => next a

/-- Extend pending and blocked computations too. A new search budget may be zero. -/
def extend (s : Work ok (Option S)) (next : S → Program I (Option S)) : Work ok (Option S) :=
  ⟨(paths s).map (fun t => ⟨t.hist,t.sat,t.body.bind (chain next)⟩), [], []⟩

/-- For every valid world and live outcome the checkpoint represents that
outcome exactly when the batch program returns it. Invalid worlds and
definite mismatches impose no obligation. -/
def Exact (s : Work ok (Option S)) (p : Program I (Option S)) :=
  ∀ w, ok w → ∀ o, live o → (represents s w o ↔ run w p = o)

/-- Appending an event preserves exactness. Factor each live outcome through a live prior using the bind equation. -/
theorem extend_ok {s : Work ok (Option S)} {p : Program I (Option S)} (e : Exact s p)
    (next : S → Program I (Option S)) : Exact (extend s next) (p.bind (chain next)) := by
  intro w hw o l
  have eq (a : End (Option S)) (ha : live a) :=
    (paths_ok s w a ha).trans (e w hw a ha)
  simp only [extend, represents, Work.blocked, pending, List.not_mem_nil, false_and, exists_false, or_false,
    List.mem_map, run_bind]
  constructor
  · rintro ⟨_, ⟨t,mt,rfl⟩,ag,r⟩
    change run w (t.body.bind (chain next)) = o at r
    rw [run_bind] at r
    have alive : live (run w t.body) := by
      cases h : run w t.body with
      | gap => trivial
      | value v =>
        cases v
        · rw [h] at r; cases r; contradiction
        · trivial
    rw [(eq _ alive).mp ⟨t,mt,ag,rfl⟩]
    exact r
  · intro r
    have alive : live (run w p) := by
      cases h : run w p with
      | gap => trivial
      | value v =>
        cases v
        · rw [h] at r; cases r; contradiction
        · trivial
    obtain ⟨t,mt,ag,rt⟩ := (eq _ alive).mpr rfl
    refine ⟨_, ⟨t,mt,rfl⟩,ag,?_⟩
    change run w (t.body.bind (chain next)) = o
    rw [run_bind,rt]
    exact r
/-- Batch semantics of a sequence of client-defined observations. -/
def batch (next : Event → S → Program I (Option S)) (p : Program I (Option S))
    (events : List Event) :=
  events.foldl (fun a e => a.bind (chain (next e))) p

/-- Each append consumes its own budget. Zero leaves the entire event pending. -/
def replay (f : Finder ok) (next : Event → S → Program I (Option S))
    (s : Work ok (Option S)) (events : List (Event × Nat)) :=
  events.foldl (fun a e => advance f e.2 (extend a (next e.1))) s

/-- For every program and satisfiable empty history the initial frontier
is exact for that program. Apply initial coverage and empty agreement. -/
theorem start_exact (p : Program I (Option S)) (sat : Sat ok []) :
    Exact (start p [] sat) p := by
  intro w _ o _
  rw [initial]
  simp [Agrees]

/-- For every finder and budget, advancing an exact frontier keeps it exact
for the same program. Chain per-world coverage with the assumed equivalence. -/
theorem advance_exact {s : Work ok (Option S)} {p : Program I (Option S)}
    (f : Finder ok) (h : Exact s p) (n : Nat) : Exact (advance f n s) p :=
  fun w hw o l => (exact_at f s w hw o n).trans (h w hw o l)

/-- For every exact starting frontier and program, replay with any finder,
step and budget schedule is exact for the corresponding batch of events.
Induct on the list, applying extension and advancement at each event. -/
theorem replay_exact (f : Finder ok) (next : Event → S → Program I (Option S))
    (events : List (Event × Nat)) {s : Work ok (Option S)}
    {p : Program I (Option S)} (h : Exact s p) :
    Exact (replay f next s events) (batch next p (events.map (·.1))) := by
  induction events generalizing s p with
  | nil => exact h
  | cons e es ih => exact ih (advance_exact f (extend_ok h _) e.2)
/-- Both the ready and blocked queues are empty. Completed paths may
still include model gaps. -/
def finished {A : Type} (s : Work ok A) : Bool :=
  s.todo.isEmpty && s.blocked.isEmpty

/-- Diagnostic projection for small reference worlds. Evaluate pending paths
directly. Only matching successors are shown, so absence here cannot certify
exclusion. The caller supplies admissible worlds and the observable view. -/
def associations [∀ q, DecidableEq (I.A q)] (view : World I → S → V)
    (worlds : List (World I)) (s : Work ok (Option S)) : List (Nat × V) :=
  worlds.zipIdx.flatMap fun (w, i) => (paths s).flatMap fun t =>
    if matchesPath w t.hist then
      match run w t.body with
      | .value (some v) => [(i, view w v)]
      | .value none => []
      | .gap _ => []
    else []
/-- At each origin, extending a batch program implements one semantic
history step. Split on the prior run, including mismatches and gaps. -/
theorem step_exact {I : Interface} {S : Type} (p : Program I (Option S))
    (next : S → Program I (Option S)) (w : World I) :
    run w (p.bind (chain next)) =
      Origins.step (fun u => run u p) (fun u s => run u (next s)) w := by
  rw [run_bind]
  simp only [Origins.step]
  cases run w p with
  | gap => rfl
  | value v => cases v <;> rfl
open Origins
variable {E C : Type} {b : Contract (World I) E}

/-- A finite domain for a relational history. Require joint coverage before
examining the trace, including starts which later converge or disagree. -/
structure Domain (a : Starts b S C) where
  /-- Each entry carries the original assignment and its own start. -/
  entries : List (World I × S)
  /-- The entries represent precisely the admitted pairs. -/
  covers : ∀ w s, (w,s) ∈ entries ↔ a.admits w s

/-- Replay separately at each initial state. The original origin stays
available for checking the context, even after a reset. -/
def Domain.runEach {a : Starts b S C} (d : Domain a) {Event : Type}
    (f : Finder b.valid) (step : Event → S → Program I (Option S))
    (events : List (Event × Nat)) :=
  d.entries.map fun origin =>
    (origin, replay f step (start (.ret (some origin.2)) []
      (by obtain ⟨w,hw⟩ := b.hasWorld; exact ⟨w,hw,by simp [Agrees]⟩)) events)

/-- For any domain, finder, step function and event schedule, fix a
world, a start and a {name}`live` outcome. Some work listed by
{name}`Domain.runEach` for that pair represents the outcome in that world
exactly when both conditions hold.

* {name}`Starts.admits` permits that world and start.
* Running {name}`batch` from that start in that world returns the outcome.

A definite mismatch imposes no obligation. Use {name}`Domain.covers` to
identify the listed pairs and apply {name}`replay_exact` at each pair. -/
theorem Domain.runEach_exact {a : Starts b S C} (d : Domain a) {Event : Type}
    (f : Finder b.valid) (step : Event → S → Program I (Option S))
    (events : List (Event × Nat)) (w : World I) (s : S) (o : End (Option S)) (ho : live o) :
    (∃ work, ((w,s),work) ∈ d.runEach f step events ∧ represents work w o) ↔
      a.admits w s ∧ run w (batch step (.ret (some s)) (events.map Prod.fst)) = o := by
  have sat : Sat b.valid [] := by
    obtain ⟨u,hu⟩ := b.hasWorld
    exact ⟨u,hu,by simp [Agrees]⟩
  have eq (h : a.admits w s) := replay_exact f step events
    (start_exact (.ret (some s)) sat) w ((a.worlds w).mp ⟨s,h⟩) o ho
  constructor
  · rintro ⟨work,mem,r⟩
    obtain ⟨_,hm,he⟩ := List.mem_map.mp mem
    cases he
    have h := (d.covers _ _).mp hm
    exact ⟨h,(eq h).mp r⟩
  · rintro ⟨h,r⟩
    exact ⟨_, List.mem_map.mpr ⟨(w,s),(d.covers _ _).mpr h,rfl⟩,(eq h).mpr r⟩
end Interactive
end BelayFoundations

namespace BelayFoundations.Origins
open Exec Interactive Search
variable {E S C : Type}
/-- For every initial relation, finder, step, schedule, world and live outcome,
some admitted start at that world represents the outcome after replay exactly
when some admitted start produces it in batch. Apply replay exactness to
each start using the world coverage law. -/
theorem relational_replay {I : Interface} {b : Contract (World I) E} {Event : Type}
    (a : Starts b S C) (sat : Sat b.valid []) (f : Finder b.valid)
    (step : Event → S → Program I (Option S)) (events : List (Event × Nat))
    (w : World I) (o : End (Option S)) (ho : live o) :
    (∃ s, a.admits w s ∧ represents
      (replay f step (start (.ret (some s)) [] sat) events) w o) ↔
    ∃ s, a.admits w s ∧ run w (batch step (.ret (some s)) (events.map Prod.fst)) = o := by
  apply exists_congr
  intro s
  apply and_congr_right
  intro h
  exact replay_exact f step events (start_exact (.ret (some s)) sat)
    w ((a.worlds w).mp ⟨s,h⟩) o ho

end BelayFoundations.Origins
