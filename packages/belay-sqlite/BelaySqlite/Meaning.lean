import BelaySqlite.DecisionLaws
import BelaySqlite.Execution
import BelaySqlite.Prepare.StatementLaws
import BelaySqlite.StateLaws

set_option doc.verso true

/-! Project a statement to the ordinary connection interface. Keep the end
intact until after interpretation to retain the actual successor of each reply. -/

namespace BelaySqlite
open Belay.Sqlite.Model BelayFoundations.Exec

/-- At the connection boundary a gap has no response. A delivered error,
like a success, carries the connection and host position for the next request. -/
def observation : End (Result × Session) → Option (Reply × Session)
  | .gap _ => none
  | .value (result, s) => some (result.reply, s)

/-- All observations of one statement at the given public decisions. A gap
and a returned branch can coexist. This rule hides only local decisions.
For a commitment shared across calls, keep its value in the public world
or bind it around the whole client. -/
def admitsWith (evaluate : Evaluate) (profile : Profile) (u : World Public) (s : Session) (request : Request)
    (o : Option (Reply × Session)) : Prop :=
  ∃ e, allowed (step profile request s evaluate) u e ∧ observation e = o

/-- Admissions of the standalone engine, with no additional statement rules. -/
def admits := admitsWith unsupported

variable (profile : Profile) (u : World Public) (s : Session)

/-- For every extension and request, even a stale hint gives the same
program as fresh execution. This preserves both interpretations, including
errors, gaps and all successors. Proof sketch: rewrite by the checked
request law before inspecting any runtime result. -/
theorem step_fresh (request : Request) (evaluate : Evaluate)
    (hint : Option { p : Prepared // p.written = request.written }) :
    step profile request s evaluate hint = step profile request s evaluate := by
  unfold step
  rw [Request.check_eq_fresh request _ _ _ hint]

/-- Every checked receipt witnesses its own public observation, including
a stop. Proof sketch: apply log soundness before projecting the end. -/
theorem receipt_admitted {request : Request} {evaluate : Evaluate}
    (receipt : Receipt profile request s evaluate u) {e} (ok : receipt.check = some e) :
    admitsWith evaluate profile u s request (observation e) :=
  ⟨e, (validate_allowed ok).2, rfl⟩

/-- Every BEGIN mode reports precisely its publication and advances once.
Proof sketch: reduce the empty binding check and control dispatch. The
resulting program returns one pair, so its interpretation is a singleton. -/
theorem admits_begin (m : Syntax.BeginMode) (o : Option (Reply × Session)) :
    admits profile u s ⟨.begin m, []⟩ o ↔
      o = some ((s.connection.publish .begin).1, s.advance (s.connection.publish .begin).2) := by
  constructor
  · rintro ⟨e, h, rfl⟩
    change End.value _ = e at h
    subst e
    rfl
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

/-- Every COMMIT reports precisely its publication and advances once.
Proof sketch: reduce the empty binding check and control dispatch. The
resulting program returns one pair, so its interpretation is a singleton. -/
theorem admits_commit (o : Option (Reply × Session)) :
    admits profile u s ⟨.commit, []⟩ o ↔
      o = some ((s.connection.publish .commit).1, s.advance (s.connection.publish .commit).2) := by
  constructor
  · rintro ⟨e, h, rfl⟩
    change End.value _ = e at h
    subst e
    rfl
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

/-- Every ROLLBACK reports precisely its publication and advances once.
Proof sketch: reduce the empty binding check and control dispatch. The
resulting program returns one pair, so its interpretation is a singleton. -/
theorem admits_rollback (o : Option (Reply × Session)) :
    admits profile u s ⟨.rollback, []⟩ o ↔
      o = some ((s.connection.publish .rollback).1, s.advance (s.connection.publish .rollback).2) := by
  constructor
  · rintro ⟨e, h, rfl⟩
    change End.value _ = e at h
    subst e
    rfl
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

/-- For every execution input and both schedules, the receipt reproduces
the entire direct end, including any gap. Proof sketch: specialize
{name}`validate_record` at this statement program. -/
theorem check_capture (request : Request) (evaluate : Evaluate) (h : World Public) :
    (capture profile request s evaluate u h).check =
      some (replay (world u h) (step profile request s evaluate)) :=
  validate_record u h _

/-- Every delivered effect uses the statement session's next clock position.
Proof sketch: induct on the effect program. Both public reads and hidden
choices yield a value on a branch that reaches a reply. Publication
advances once, independently of the effect. -/
private theorem delivered (p : Prepared) (program : Program Ops Effect)
    {r : Result} {t : Session}
    (ok : allowed (program.bind fun e => .ret (deliver s p e)) u (.value (r, t))) :
    t = s.advance t.connection := by
  induction program with
  | ret e =>
    change End.value (deliver s p e) = End.value (r, t) at ok
    cases (congrArg Prod.snd (End.value.inj ok) : (deliver s p e).2 = t)
    rfl
  | gap => cases (show End.gap _ = End.value (r, t) from ok)
  | ask q k ih =>
    obtain ⟨middle, read, tail⟩ := ok
    cases middle with
    | value a => exact ih a tail
    | gap reason => cases (show End.gap reason = End.value (r, t) from tail)

/-- Every returned branch of every checked statement preserves the clock
schedule and advances once, including preparation errors and failed writes.
Proof sketch: split resolution and binding before using the publication law
on the selected effect. No gap can yield a response. -/
theorem advances {evaluate : Evaluate} {request : Request} {reply : Reply} {t : Session}
    (ok : admitsWith evaluate profile u s request (some (reply, t))) :
    t = s.advance t.connection := by
  obtain ⟨e, ok, obs⟩ := ok
  cases e with
  | gap => contradiction
  | value pair =>
    obtain ⟨r, next⟩ := pair
    cases obs
    unfold step at ok
    split at ok
    · rename_i stop _
      cases stop with
      | failed =>
        change End.value _ = End.value _ at ok
        cases ok
        rfl
      | restricted | binding => cases (show End.gap _ = End.value (r, t) from ok)
    · rename_i program checked
      obtain ⟨p, rfl⟩ := request.checked _ _ _ _ checked
      unfold execute at ok
      split at ok
      · cases (show End.gap _ = End.value (r, t) from ok)
      · split at ok
        · cases (show End.gap _ = End.value (r, t) from ok)
        · exact delivered u s _ _ ok

end BelaySqlite
