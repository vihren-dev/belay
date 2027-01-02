import BelaySqlite.CleanupLaws

set_option doc.verso true

/-! Legal initial tables remain legal in both transaction images. -/

namespace BelaySqlite.Cleanup
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Distinct signed rowids, exactly one nullable signed integer per row
and a cardinality representable by SQLite COUNT. -/
def Good (rows : List Row) : Prop :=
  (rows.map Row.rowid).Nodup ∧
  (∀ r ∈ rows, validRowid r.rowid ∧
    (r.values = [.null] ∨ ∃ i, validRowid i ∧ r.values = [.integer i])) ∧
  rows.length < 2 ^ 63

/-- Restricting the table cannot introduce duplicate keys, invalid cells
or overflow. Proof sketch: filtering gives a sublist, also after projection. -/
theorem Good.filter {rows : List Row} (h : Good rows) (p : Row → Bool) :
    Good (rows.filter p) :=
  have sub := List.filter_sublist (p := p) (l := rows)
  ⟨h.1.sublist (sub.map Row.rowid), fun r m => h.2.1 r (sub.subset m),
    Nat.lt_of_le_of_lt sub.length_le h.2.2⟩

/-- The connection has the form {name}`session` for some rows, optional
saved rows, counters and index. Both images use the sessions schema,
the clock is absent and both settings are off. The live rows satisfy
{name}`Good`. Saved rows must also satisfy {name}`Good` when present.
An idle connection has no saved rows to check. -/
def Admissible (s : Session) : Prop :=
  ∃ rows saved c i, s = session rows saved c i ∧ Good rows ∧ ∀ prior ∈ saved, Good prior

/-- Every legal seed starts admissible. Proof sketch: the connection is idle. -/
theorem initial_valid {rows : List Row} (h : Good rows) : Admissible (initial rows) :=
  ⟨rows, none, .newConnection, 0, rfl, h, by simp⟩

/-- For every public world, polarity and cleanup command, start in
any {name}`Admissible` session. If {name}`admitsWith` under {name}`evaluate`
and {name}`Profile.pinned` admits a reply and successor for that
{name}`request`, the successor is {name}`Admissible`, even on a SQL error.
Proof sketch: the unique answer either filters, restores, saves or leaves
the table unchanged. Only the filter needs a new validity proof. -/
theorem preserve {s t : Session} {b : Bool} {cmd : Command} {u : World Public} {r : Reply}
    (h : Admissible s) (ha : admitsWith evaluate .pinned u s (request b cmd) (some (r, t))) :
    Admissible t := by
  obtain ⟨rows, saved, c, i, rfl, live, stored⟩ := h
  have eq := congrArg Prod.snd (Option.some.inj ((admission b cmd rows saved c i u _).mp ha))
  change t = _ at eq
  subst t
  cases cmd with
  | count => exact ⟨_, _, _, _, rfl, live, stored⟩
  | purge => exact ⟨_, _, _, _, rfl, live.filter _, stored⟩
  | start | save | undo =>
    cases saved <;> simp only [Option.mem_def, Option.some.injEq, forall_eq'] at stored <;>
      exact ⟨_, _, _, _, rfl, by assumption, by simp [live] <;> assumption⟩

end BelaySqlite.Cleanup
