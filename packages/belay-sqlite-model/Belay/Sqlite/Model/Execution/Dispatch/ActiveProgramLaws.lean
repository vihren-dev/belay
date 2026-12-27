module

public import Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
import all Belay.Sqlite.Model.Execution.Dispatch.SessionStep

public section

set_option doc.verso true

/-! Relate the program selected for symbolic analysis to ordinary execution. -/

namespace Belay.Sqlite.Model.SqliteSystem

variable {s : SqliteSystem} {id : Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql}

/-- For every system, handle identifier, context and written statement, if
{name}`activeProgram` without a key returns a handle and program, then for
all clocks, indices, parameters and recording flags {name}`sessionCoverage`
equals {name}`executePlan` on that handle and program. This includes gaps
and all retained executions. No conclusion follows for a missing program.
Proof sketch: inspect the lookup and compilation. Only a ready compilation
can supply the pair, which {name}`runCompiled` then executes unchanged. -/
theorem sessionCoverage_active (active : s.activeProgram id none ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value) (recorded : Bool) :
    s.sessionCoverage id ctx clock index sql params recorded =
      s.executePlan id h p ctx.profile clock index params recorded := by
  cases lookup : s.handles.lookup id with
  | none => simp [activeProgram, lookup] at active
  | some original =>
    cases compiled : original.compile (s.locks id original) ctx .v2 sql with
    | error => simp [activeProgram, lookup, compiled, Except.toOption] at active
    | ok prepared =>
      cases prepared <;> simp [activeProgram, lookup, compiled, Except.toOption] at active
      obtain ⟨rfl, rfl⟩ := active
      simp only [sessionCoverage, lookup, compiled, runCompiled]

/-- For every system, handle identifier, statement key, context and supplied
syntax, suppose {name}`activeProgram` at that key returns a handle and
program. For every clock, index, parameter list and recording flag, the
entire result of {name}`preparedCoverage` equals {name}`executePlan` on
that pair, including any gap and retained executions. This says nothing
about missing statements or handles, expired legacy statements or failed
recompilation. Proof sketch: a current statement runs directly. For a
stale statement, rule out the legacy API and inspect compilation of the
saved SQL. In both newer APIs a ready result saves the replacement under
the original key before executing it. -/
theorem preparedCoverage_active {key : Int}
    (active : s.activeProgram id (some key) ctx sql = some (h, p))
    (clock : Option Clock) (index : Nat) (params : List Value) (recorded : Bool) :
    s.preparedCoverage id key ctx clock index params recorded =
      s.executePlan id h p ctx.profile clock index params recorded := by
  cases lookup : s.handles.lookup id with
  | none => simp [activeProgram, lookup] at active
  | some original =>
    cases saved : original.statements.lookup key with
    | none => simp [activeProgram, lookup, saved] at active
    | some old =>
      cases current : old.current original with
      | true =>
        simp [activeProgram, lookup, saved, current] at active
        obtain ⟨rfl, rfl⟩ := active
        simp [preparedCoverage, lookup, saved, current]
      | false =>
        cases api : old.api with
        | v1 =>
          simp [activeProgram, lookup, saved, current, api, guard] at active
          contradiction
        | v2 | v3 =>
          cases compiled : original.compile (s.locks id original) ctx old.api old.sql with
          | error =>
            simp [api] at compiled
            simp [activeProgram, lookup, saved, current, api, compiled, guard, Except.toOption] at active
          | ok prepared =>
            simp [api] at compiled
            cases prepared <;> simp [activeProgram, lookup, saved, current, api, compiled, guard, Except.toOption] at active
            obtain ⟨rfl, rfl⟩ := active
            simp [preparedCoverage, lookup, saved, current, api, compiled, runCompiled]

end Belay.Sqlite.Model.SqliteSystem
