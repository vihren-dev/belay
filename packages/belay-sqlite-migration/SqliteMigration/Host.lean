import SqliteMigration.Acceptance
import Belay.Sqlite.Program.Monad

set_option doc.verso true

/-! Compare the actual compiled SQL application with the reference
interaction. Project each complete history only after execution. -/

namespace SqliteMigration.Host
open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite (Session Evaluate Public)
open BelaySqlite.Host
open BelayFoundations.Exec (World)

variable {α : Type}

/-- Retain the same statement syntax and the ordered bindings. -/
def issued (q : BelaySqlite.Request) : Request := ⟨q.written, q.values⟩

/-- At the public interaction boundary a stopped history keeps its last
request. The diagnostic and intermediate session images remain available
in the richer replacement history. -/
def visible : History α → Run Session Event Unit α
  | .done a s => ⟨[], .ret a s⟩
  | .stopped q _ _ => ⟨[.request (issued q)], .unsupported ()⟩
  | .answered q r _ tail =>
    (visible tail).prepend [.request (issued q), .response (response r.reply)]

/-- Converting any public response back to the evaluator preserves the
original reply, including the delivered row order. Proof by cases. -/
private theorem round_trip (a : BelaySqlite.Reply) : reply (response a) = a := by
  cases a <;> rfl

/-- Converting any evaluator image of a public reply restores that reply.
Proof by cases on the three reply constructors. -/
private theorem restore (a : Reply) : response (reply a) = a := by
  cases a <;> rfl

variable (profile : Profile) (u : World Public) (evaluate : Evaluate)

/-- For every public SQL program and start, projecting permitted histories
gives exactly the interaction traces admitted by the same individual
statements. This includes a stop beside returning alternatives.
Proof sketch: induct on the program, match the request and peel off the
same result and successor. Convert replies in both directions. -/
theorem traces (p : Sql α) (s : Session) (o : Run Session Event Unit α) :
    (∃ h, Permits profile u evaluate p s h ∧ visible h = o) ↔
      Observes (BelaySqlite.admitsWith evaluate profile u) p.program s o := by
  induction p generalizing s o with
  | pure a =>
    constructor
    · rintro ⟨h, ok, rfl⟩
      rw [← (pure_iff ..).mp ok]
      exact .done a s
    · intro h
      cases h
      exact ⟨_, (pure_iff ..).mpr rfl, rfl⟩
  | exec stmt values k ih =>
    let q : BelaySqlite.Request := ⟨stmt, values⟩
    have law := exec_iff profile u evaluate q k s
    constructor
    · rintro ⟨h, ok, rfl⟩
      rcases (law h).mp ok with ⟨why, gap, rfl⟩ | ⟨r, t, tail, ans, rest, rfl⟩
      · exact .stop ⟨_, gap, rfl⟩
      · exact .returned (a := response r.reply) (t := t)
          ⟨_, ans, by rw [round_trip]; rfl⟩ ((ih _ _ _).mp ⟨_, rest, rfl⟩)
    · intro h
      cases h with
      | stop gap =>
        obtain ⟨e, he, obs⟩ := gap
        cases e with
        | gap why => exact ⟨_, (law _).mpr (.inl ⟨why, he, rfl⟩), rfl⟩
        | value pair => cases obs
      | @returned _ _ _ a t rest ans tail =>
        obtain ⟨e, he, obs⟩ := ans
        cases e with
        | gap why => cases obs
        | value pair =>
          obtain ⟨r, next⟩ := pair
          simp only [BelaySqlite.observation, Option.some.injEq, Prod.mk.injEq] at obs
          obtain ⟨hr, rfl⟩ := obs
          obtain ⟨tr, ht, rfl⟩ := (ih a _ _).mpr tail
          refine ⟨_, (law _).mpr (.inr ⟨r, _, tr, he, ?_, rfl⟩), ?_⟩
          · rw [hr, restore]; exact ht
          · rw [visible, hr, restore]; rfl

/-- For every transaction-control application in the control scope, the
integrated host and the reference give exactly the same observations from
every state. Proof sketch: use the proved control correspondence and the
two-way history projection. Built-in control dispatch bypasses the evaluator. -/
theorem controls (p : Sql α) (ok : InScope Control.scope p.program)
    (s : State) (o : Run Session Event Unit α) :
    (∃ r, Executes (specification { profile, mode := .execution }) p.program s r ∧ project r = o) ↔
    ∃ h, Permits profile u BelaySqlite.Write.evaluate p (view s) h ∧ visible h = o := by
  rw [traces]
  apply Control.clients _ _ _ ok s o
  intro t q e ctrl result
  have law := builtIn_publishes profile u t q e ctrl result
  cases ctrl <;> exact law

end SqliteMigration.Host
