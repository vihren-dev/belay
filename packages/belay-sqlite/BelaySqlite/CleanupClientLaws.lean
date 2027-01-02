import BelaySqlite.CleanupLaws

set_option doc.verso true

/-! Complete histories of committing cleanup, dry run and retry.
These results use the public program and no reference implementation. -/

namespace BelaySqlite.Cleanup
open Belay.Sqlite.Model BelayFoundations.Exec

variable (b : Bool) (rows : List Row) (w : World Ops)

/-- Restricting to the opposite polarity leaves no selected occurrence.
Proof sketch: fuse the two filters and use complementarity. -/
theorem recount : (rows.filter (selected (!b))).filter (selected b) = [] := by
  rw [List.filter_filter]
  apply List.filter_eq_nil_iff.mpr
  intro r _
  simp [complement]

/-- If the count is zero the original rows already equal the survivors.
Proof sketch: every occurrence fails the first filter and therefore passes
the complement. -/
theorem skip (zero : (rows.filter (selected b)).length = 0) :
    rows.filter (selected (!b)) = rows := by
  apply List.filter_eq_self.mpr
  intro r m
  have no := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp zero) r m
  simp [complement, no]

/-- For either polarity, every world, cleanup command and continuation,
start with any rows, optional saved image, counters and index in
{name}`session`. For a client asking for that command, {name}`playWith`
records the reply and successor from {name}`answer`. It then runs the
continuation for that reply on the successor, even for an error reply.
Proof sketch: apply {name}`exact_step` and reduce the first replay. -/
theorem play_ask (saved : Option (List Row)) (counters : Counters) (i : Nat)
    (cmd : Command) (k : Reply → Client) :
    playWith w b (.ask cmd k) (session rows saved counters i) =
      let a := answer b cmd rows saved counters i
      .response cmd a.1 a.2 (playWith w b (k a.1) a.2) := by
  obtain ⟨r, eq, reply⟩ := exact_step b cmd rows saved counters i
  rw [playWith, eq]
  simp only [replay, run, reply]

/-- The expected last three replies. The recount is zero. Commit keeps
the complement and dry run restores the saved rows. Neither resets counts. -/
def closed (dry : Bool) (c : Counters) (i : Nat) (b : Bool) (rows : List Row) : History :=
  let kept := rows.filter (selected (!b))
  let after := if dry then rows else kept
  let last := counted (if dry then (rows.filter (selected b)).length else 0)
  .response .count (counted 0) (session kept (some rows) c (i + 1))
    (.response (if dry then .undo else .save) (.done 0) (session after none c (i + 2))
      (.response .count last (session after none c (i + 3))
        (.done last (session after none c (i + 3)))))

/-- For either polarity, either dry-run setting and every world, take
any original rows, counters and index. In the starting {name}`session`,
the live rows are the original rows selected by the opposite polarity,
and the saved image contains the original rows. Running {name}`confirm`
with {name}`playWith` gives exactly the history in {name}`closed`.
Proof sketch: rewrite the three requests, use the empty recount, then
split on the dry-run flag. -/
theorem confirm_exact (dry : Bool) (c : Counters) (i : Nat) :
    playWith w b (confirm dry) (session (rows.filter (selected (!b))) (some rows) c i) =
      closed dry c i b rows := by
  cases dry <;> simp only [confirm, closed, Program.query, play_ask, answer, recount,
    List.length_nil, show (counted 0 != counted 0) = false from rfl, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
  all_goals rfl

/-- Expected cleanup on a new connection. A zero count skips the DELETE
completely. A positive count updates changes and the total by that count. -/
def expected (b dry : Bool) (rows : List Row) : History :=
  let c := Counters.newConnection
  let n := (rows.filter (selected b)).length
  let updated := c.apply { changes := some n, total := n }
  .response .start (.done 0) (session rows (some rows) c 1)
    (.response .count (counted n) (session rows (some rows) c 2)
      (if n = 0 then closed dry c 2 b rows else
        .response .purge (.done n) (session (rows.filter (selected (!b))) (some rows) updated 3)
          (closed dry updated 3 b rows)))

/-- For either polarity, either commit mode and every original table,
actual execution has the expected complete history. This identifies the
surviving rowid and cell pairs, skipped writes, counters and final count.
Proof sketch: expose the first two commands. If no rows match, use
{name}`skip`. Otherwise the write produces the complement. Finish both
branches with {name}`confirm_exact`. -/
theorem cleanup_exact (dry : Bool) :
    playWith w b (cleanup dry) (initial rows) = expected b dry rows := by
  change playWith w b (cleanup dry) (session rows none .newConnection 0) = _
  simp only [cleanup, expected, play_ask, answer]
  by_cases zero : (rows.filter (selected b)).length = 0
  · have close := confirm_exact b rows w dry .newConnection 2
    rw [skip b rows zero] at close
    simp only [zero, ite_true, show (counted 0 != counted 0) = false from rfl, Bool.false_eq_true, ite_false]
    exact congrArg _ (congrArg _ close)
  · have yes : (counted (rows.filter (selected b)).length != counted 0) = true := by
      simp [counted, bne_iff_ne, zero]
    simp only [yes, ite_true, zero, ite_false, play_ask, answer, confirm_exact]

/-- Retry observes three control errors, two change counts and a final
read of the restored image. The rollback keeps the second counter update. -/
def retried (b : Bool) (rows : List Row) : History :=
  let n := (rows.filter (selected b)).length
  let kept := rows.filter (selected (!b))
  let c := Counters.newConnection
  let first := c.apply { changes := some n, total := n }
  let second := first.apply { changes := some 0, total := 0 }
  let last := session rows none second 8
  .response .save (.error 1) (session rows none c 1) <|
  .response .start (.done 0) (session rows (some rows) c 2) <|
  .response .start (.error 1) (session rows (some rows) c 3) <|
  .response .purge (.done n) (session kept (some rows) first 4) <|
  .response .purge (.done 0) (session kept (some rows) second 5) <|
  .response .undo (.done 0) (session rows none second 6) <|
  .response .undo (.error 1) (session rows none second 7) <|
  .response .count (counted n) last (.done (counted n) last)

/-- For either polarity, every row list and every world, {name}`playWith`
on {name}`retry` from {name}`initial` with those rows gives exactly
{name}`retried` for that polarity and those rows.
Proof sketch: expose the eight requests. Filtering the survivors again
is idempotent and the second deletion finds no selected rows. -/
theorem retry_exact :
    playWith w b retry (initial rows) = retried b rows := by
  change playWith w b (.ask .save fun _ => .ask .start fun _ => .ask .start fun _ =>
    .ask .purge fun _ => .ask .purge fun _ => .ask .undo fun _ => .ask .undo fun _ =>
      .ask .count .ret) (session rows none .newConnection 0) = _
  have idem : (rows.filter (selected (!b))).filter (selected (!b)) =
      rows.filter (selected (!b)) := by simp [List.filter_filter]
  simp only [play_ask, answer, recount, idem]
  rfl

end BelaySqlite.Cleanup
