import Belay.Sqlite.Claims.WeakestPrecondition
import Belay.Sqlite.Claims.ExecutionBranches

set_option doc.verso true

/-! Relate the host's evidence for one branch to its observable core execution. -/

namespace Belay.Sqlite
open Belay.Core Interaction Model

variable {α : Type}

/-- Retain the state used by the next command. Earlier evidence stays in the host context. -/
def ExecutionContext.state (start : ExecutionContext) : State :=
  ⟨start.clock, start.index, start.connection⟩

/-- Recover requests from host control flow. A missing reply at a command
records the attempted request before the stop. -/
def Sql.events : Sql α → List Reply → List Event
  | .pure _, _ => []
  | .exec stmt args _, [] => [.request ⟨stmt, args⟩]
  | .exec stmt args k, reply :: rest =>
    .request ⟨stmt, args⟩ :: .response reply :: (k reply).events rest

/-- Record the final state only when the program actually returns. -/
def Sql.record (p : Sql α) (s : State) (r : SqlRun α) : Belay.Core.Run State Event Unit α :=
  ⟨p.events r.replies, match r.value with
    | none => .unsupported ()
    | some a => .ret a ⟨s.clock, s.index + r.outputs.length, r.connection⟩⟩

/-- A continued command prefixes exactly two events and advances the clock index once.
Proof sketch: expand the trace and associate the two index additions. -/
private theorem record_cons (stmt : Syntax.Statement) (args : List Value) (k : Reply → Sql α)
    (s : State) (found : StatementExecution) (x : Reply) (r : SqlRun α) :
    (Sql.exec stmt args k).record s
      { r with outputs := found.output :: r.outputs, replies := x :: r.replies } =
    ((k x).record (s.advance found.next) r).prepend [.request ⟨stmt, args⟩, .response x] := by
  simp [Sql.record, Sql.events, Belay.Core.Run.prepend, State.advance, Nat.add_assoc, Nat.add_comm 1]

/-- Every host branch is a core execution. Proof sketch: each continued
constructor gives both the chosen reply and the successor required by the core step. -/
theorem Sql.Branch.executes {p : Sql α} {s : State} {r : SqlRun α}
    (h : p.Branch s.clock s.index s.connection r) :
    Executes (specification runContext) p.program s (p.record s r) := by
  obtain ⟨clock, index, conn⟩ := s
  dsimp only at h
  induction h with
  | pure a clock index conn => exact .done a _
  | @stopped stmt args k clock index conn reason step =>
    apply Executes.unsupported
    change Admits _ _ _ _
    simp only [Admits, step]
    exact .inl rfl
  | @covered stmt args k clock index conn reason found x r step member choice later ih =>
    rw [record_cons]
    refine Executes.returned ?_ ih
    change Admits _ _ _ _
    simp only [Admits, step]
    exact .inr ⟨found, member, x, choice, rfl⟩
  | @continued stmt args k clock index conn actual next others found x r step member choice later ih =>
    rw [record_cons]
    refine Executes.returned ?_ ih
    change Admits _ _ _ _
    unfold Admits
    simp only [step]
    exact ⟨found, member, x, choice, rfl⟩

/-- Every core execution has host evidence. Proof sketch: invert the core step.
A continued step supplies one execution and its reply, and induction supplies the
remaining evidence at its own successor. An incomplete step also admits a stopped trace. -/
theorem Sql.exists_branch {p : Sql α} {s : State} {u : Belay.Core.Run State Event Unit α}
    (h : Executes (specification runContext) p.program s u) :
    ∃ r, p.Branch s.clock s.index s.connection r ∧ p.record s r = u := by
  induction p generalizing s u with
  | pure a =>
    rw [program, Executes.done_iff] at h
    exact ⟨_, .pure a _ _ _, h.symm⟩
  | exec stmt args k ih =>
    rw [program, Executes.ask_iff] at h
    simp only [specification, Admits] at h
    cases step : runScriptStep runContext s.clock s.index s.connection stmt args with
    | ended reason =>
      simp only [step] at h
      rcases h with ⟨es, x, t, v, stop | ⟨found, mem, y, allowed, eq⟩, tail, rfl⟩ |
        ⟨_, _, stop | ⟨_, _, _, _, eq⟩, rfl⟩ | ⟨_, stop | ⟨_, _, _, _, eq⟩, _⟩
      · cases stop
      · cases eq
        obtain ⟨r, branch, rfl⟩ := ih _ tail
        exact ⟨_, .covered step mem allowed branch, record_cons _ _ _ _ _ _ _⟩
      · cases stop
        exact ⟨_, .stopped step, rfl⟩
      · cases eq
      · cases stop
      · cases eq
    | continued actual next others =>
      simp only [step] at h
      rcases h with ⟨es, x, t, v, ⟨found, mem, y, allowed, eq⟩, tail, rfl⟩ |
        ⟨_, _, ⟨_, _, _, _, eq⟩, _⟩ | ⟨_, ⟨_, _, _, _, eq⟩, _⟩
      · cases eq
        obtain ⟨r, branch, rfl⟩ := ih _ tail
        exact ⟨_, .continued step mem allowed branch, record_cons _ _ _ _ _ _ _⟩
      · cases eq
      · cases eq

/-- If two host paths issue the same requests, receive the same replies and
return the same value, the second host can follow the first path's exact step
witnesses. Proof sketch: invert the matching branch, identify the head request
and reply, and replay the remaining path at the first successor. -/
theorem Sql.Branch.replay {p q : Sql α} {clock i db r clock' j db' t}
    (h : p.Branch clock i db r) (other : q.Branch clock' j db' t)
    (trace : p.events r.replies = q.events t.replies) (value : r.value = t.value) :
    q.Branch clock i db r := by
  induction h generalizing q clock' j db' t with
  | pure =>
    cases other with
    | pure => cases value; exact .pure _ _ _ _
    | stopped | covered | continued => simp [events] at trace
  | stopped step =>
    cases other with
    | pure | covered | continued => simp [events] at trace
    | stopped =>
      simp [events] at trace
      obtain ⟨rfl, rfl⟩ := trace
      exact .stopped step
  | continued step member allowed _ ih =>
    cases other with
    | pure | stopped => simp [events] at trace
    | continued _ _ _ later | covered _ _ _ later =>
      simp [events] at trace
      obtain ⟨⟨rfl, rfl⟩, rfl, tail⟩ := trace
      exact .continued step member allowed (ih later tail value)
  | covered step member allowed _ ih =>
    cases other with
    | pure | stopped => simp [events] at trace
    | continued _ _ _ later | covered _ _ _ later =>
      simp [events] at trace
      obtain ⟨⟨rfl, rfl⟩, rfl, tail⟩ := trace
      exact .covered step member allowed (ih later tail value)

/-- For either termination policy, the host witnesses suffice to check every
semantic execution, including the final attempted request at a gap.
Proof sketch: use the core precondition theorem, then move between witnesses
and records in each direction. -/
theorem Sql.pre_iff_branches (p : Sql α) (s : State) (allow : Bool)
    (post : α → List Event → State → Prop) :
    Program.pre (specification runContext) allow p.program post s ↔
      ∀ r, p.Branch s.clock s.index s.connection r → (p.record s r).accepts allow post := by
  rw [Program.pre_iff]
  constructor
  · exact fun all _ branch => all _ (Sql.Branch.executes (s := s) branch)
  · intro all _ execution
    obtain ⟨r, branch, rfl⟩ := Sql.exists_branch execution
    exact all r branch

/-- Only response events contribute to the concrete reply list. -/
def Interaction.Event.reply? : Event → Option Reply
  | .request _ => none
  | .response x => some x

/-- Projecting the responses from any host trace recovers the delivered replies.
Proof sketch: each continuation adds its single response to both lists. -/
theorem Sql.Branch.responses {p : Sql α} {clock i db r} (h : p.Branch clock i db r) :
    (p.events r.replies).filterMap Event.reply? = r.replies := by
  induction h with
  | pure | stopped => rfl
  | covered _ _ _ _ ih | continued _ _ _ _ ih => simp [events, List.filterMap_cons, Event.reply?, ih]

/-- Every host check on replies and final state is the corresponding core
precondition. Both policies reject gaps. For this finite adapter no branch
diverges. Proof sketch: use the branch characterization, split on the host
return and project the responses, including the caller's prior replies. -/
theorem Sql.pre_iff_check (p : Sql α) (start : ExecutionContext) (allow : Bool)
    (post : α → List Reply → State → Prop) :
    Program.pre (specification runContext) allow p.program
      (fun a es => post a (start.replies ++ es.filterMap Event.reply?)) start.state ↔
    p.check (fun a final => post a final.replies final.state) start := by
  rw [pre_iff_branches, check]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro h
  cases value : r.value <;>
    simp [record, value, Belay.Core.Run.accepts, h.responses, ExecutionContext.finish, ExecutionContext.state]

end Belay.Sqlite
