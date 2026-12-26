import Belay.Sqlite.Claims.Determinism

set_option doc.verso true

/-! Agreement for two queries with the same ranked result. Each permitted
arrangement on either side has a matching branch on the other side. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- A single returning query with one ranked result has precisely one branch
per distinct arrangement. The program can compute any function of that reply.
Proof sketch: invert the statement and pure continuation. For a row descriptor
the allowed replies are exactly the arrangements of its ranking. -/
theorem Sql.branch_row_step_iff {β : Type} {statement : Syntax.Statement} {values : List Value}
    {clock index connection} {rows : Bags.Ranked (List Value)}
    (step : runScriptStep runContext clock index connection statement values =
      .continued (.rows rows) connection [])
    (read : List Reply → β) (result : SqlRun β) :
    (Sql.exec statement values fun reply => .pure (read [reply])).Branch clock index connection result ↔
      ∃ xs, rows.arrange xs ∧ result = {
        outputs := [.rows rows], replies := [.rows xs],
        connection, value := some (read [.rows xs]) } := by
  rw [Sql.branch_continued_iff step]
  constructor
  · rintro ⟨selected, tail, allowed, later, rfl⟩
    obtain rfl := (Sql.branch_pure_iff _ _ _ _ tail).mp later
    cases selected with
    | rows xs => exact ⟨xs, allowed, rfl⟩
    | done | error => contradiction
  · rintro ⟨xs, arrangement, rfl⟩
    exact ⟨.rows xs, _, arrangement, .pure _ _ _ _, rfl⟩

/-- Two single-statement queries agree when they give the same ranking,
preserve their own connections and compute equal values on every permitted list.
The reached contexts must be related for each such list.
Proof sketch: match identical arrangements in both directions using
{name}`Sql.branch_row_step_iff`. -/
theorem Sql.ScopedAt.of_row_steps {β : Type} {related : ExecutionContext → ExecutionContext → Prop}
    {firstStatement secondStatement : Syntax.Statement} {firstValues secondValues : List Value}
    {left right : List Reply → β} {first second : ExecutionContext} {rows : Bags.Ranked (List Value)}
    (leftStep : runScriptStep runContext first.clock first.index first.connection firstStatement firstValues =
      .continued (.rows rows) first.connection [])
    (rightStep : runScriptStep runContext second.clock second.index second.connection secondStatement
      secondValues = .continued (.rows rows) second.connection [])
    (sameResult : ∀ xs, rows.arrange xs → left [.rows xs] = right [.rows xs])
    (closed : ∀ xs, rows.arrange xs → related
      (first.finish {
        outputs := [.rows rows], replies := [.rows xs],
        connection := first.connection, value := some (left [.rows xs]) })
      (second.finish {
        outputs := [.rows rows], replies := [.rows xs],
        connection := second.connection, value := some (right [.rows xs]) })) :
    Sql.ScopedAt related (Sql.exec firstStatement firstValues fun output => .pure (left [output]))
      (Sql.exec secondStatement secondValues fun output => .pure (right [output])) first second := by
  constructor
  · intro result branch
    obtain ⟨xs, allowed, rfl⟩ := (Sql.branch_row_step_iff leftStep left result).mp branch
    exact ⟨_, (Sql.branch_row_step_iff rightStep right _).mpr ⟨xs, allowed, rfl⟩,
      congrArg some (sameResult xs allowed), rfl, closed xs allowed⟩
  · intro result branch
    obtain ⟨xs, allowed, rfl⟩ := (Sql.branch_row_step_iff rightStep right result).mp branch
    exact ⟨_, (Sql.branch_row_step_iff leftStep left _).mpr ⟨xs, allowed, rfl⟩,
      congrArg some (sameResult xs allowed).symm, rfl, closed xs allowed⟩

end Belay.Sqlite
