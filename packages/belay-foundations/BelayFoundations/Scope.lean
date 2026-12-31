import BelayFoundations.App

set_option doc.verso true

/-! Stable addresses for explicit decisions in resumable tasks. Keep the
successor supply with the task across a pause. Copying an old supply replays
its names. Use one fresh child per independent task. -/

namespace BelayFoundations
open Exec

/-- A decision identified by its session key, logical event and task ancestry.
Use {name}`Key` alone for a single sequential supply. -/
structure Address where
  /-- The existing key uses a task-local reservation ordinal. -/
  key : Key
  /-- The event in which the task originated, even if it completes later. -/
  event : Nat
  /-- Child ordinals from the most recent fork back to the root. -/
  lineage : List Nat
  deriving DecidableEq, Repr

/-- A task checkpoint for name allocation. Keep this outside rolled-back user
state. Use {name}`Session.reserve` when no child tasks are needed. -/
structure Supply where
  private mk ::
  /-- Session identity. -/
  root : Nat
  /-- Originating event. -/
  event : Nat
  /-- The root task has empty ancestry. -/
  lineage : List Nat
  /-- Next reservation in this task. -/
  next : Nat
  /-- Next child created by this task, independent of its own reservations. -/
  children : Nat
  deriving DecidableEq, Repr

namespace Supply

/-- Begin the root task for a logical event. For an isolated computation use
root zero and event zero. Reusing the same pair recreates the same names. -/
def start (root event : Nat) : Supply := ⟨root, event, [], 0, 0⟩

/-- Begin the current event of a session. Use once at entry. On resumption
restore the saved supply instead of starting another event. -/
def forSession {root : Nat} {S : Type} (s : Session root S) : Supply :=
  start root s.eventIndex

/-- Reserve a name and advance the task. Reuse the returned address to share
a world read. Kind identifies the question family and domain its answer space. -/
def reserve (kind domain : Nat) : StateM Supply Address := fun s =>
  (⟨LowLevel.key s.root s.next kind domain, s.event, s.lineage⟩, {s with next := s.next+1})

/-- Allocate a child at spawn time and advance only the parent's child counter.
Pass the returned supply to the worker before scheduling it. -/
def fork : StateM Supply Supply := fun s =>
  (⟨s.root, s.event, s.children :: s.lineage, 0, 0⟩, {s with children := s.children+1})

/-- Ask a fresh question through a faithful embedding. Use {name}`reserve`
and {name}`Embedding.request` separately to delay a read or share its name. -/
def fresh {I : Interface} (e : Embedding Address I) (kind domain : Nat)
    {A : Type} (decode : (a : Address) → I.A (e.question a) → A) :
    StateT Supply (Program I) A := fun s =>
  let (a,t) := reserve kind domain s
  .ask (e.question a) fun x => .ret (decode a x,t)

/-- Successive reservations always have distinct addresses, even if both
have the same kind and domain. Their key indices differ by one. -/
theorem distinct (s : Supply) (k d l e : Nat) :
    (reserve k d s).1 ≠ (reserve l e (reserve k d s).2).1 := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self s.next) (congrArg (fun a => a.key.index) h)

/-- Forking and reserving commute, including both returned names and the
parent checkpoint. The two operations change disjoint fields. -/
theorem commute (s : Supply) (k d : Nat) :
    (do let a ← reserve k d; let t ← fork; pure (a,t) : StateM Supply _) s =
    (do let t ← fork; let a ← reserve k d; pure (a,t) : StateM Supply _) s := rfl

/-- The first reservations of consecutive children have distinct addresses
for every family and domain. Their most recent child indices differ. -/
theorem siblings (s : Supply) (k d l e : Nat) :
    (reserve k d (fork s).1).1 ≠ (reserve l e (fork (fork s).2).1).1 := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self s.children)
    (congrArg (fun a => a.lineage.headD 0) h)

/-- No two reservations in different originating events can coincide,
regardless of their counters or task ancestry. Compare the event fields. -/
theorem separate {s t : Supply} (h : s.event ≠ t.event) (k d l e : Nat) :
    (reserve k d s).1 ≠ (reserve l e t).1 :=
  fun eq => h (congrArg Address.event eq)

end Supply
end BelayFoundations
