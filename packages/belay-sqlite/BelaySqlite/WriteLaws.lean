import BelaySqlite.Write
import BelaySqlite.WriteSourceLaws
import BelaySqlite.ReadDeliveryLaws
import BelaySqlite.StateLaws

set_option doc.verso true

/-! Source order determines which writes occur. Delivery order can change
the visible list but cannot change a single write or counter. -/

namespace BelaySqlite.Write
open Belay.Sqlite.Model BelayFoundations.Exec

/-- For every write, attaching RETURNING preserves the entire run,
including an error and the earlier writes it retains. Proof sketch:
both projection branches store the original run. -/
theorem returning_run (c : Resolved.EvalContext) (cols : List (Resolved.Expr × String))
    (r : StatementRun) (plain : Unit → List Row) :
    (returningRows c cols r plain).run = r := by
  unfold returningRows
  split <;> rfl

/-- At every public world, a nonempty listing permits exactly
the ends of the consumer on one present run or a gap for a missing
entry with the message from {name}`sourceOrderGap`. Proof sketch: specialize the hidden selection law and distinguish
absence from a production with a pending error. -/
theorem alternatives (key : Decision) (first : Option StatementRun)
    (rest : List (Option StatementRun)) (k : StatementRun → Program Ops BelaySqlite.Effect)
    (u : World Public) (e : End BelaySqlite.Effect) :
    allowed (select key (first :: rest) k) u e ↔
      (none ∈ first :: rest ∧ e = .gap (sourceOrderGap key)) ∨
      ∃ source, some source ∈ first :: rest ∧ allowed (k source) u e := by
  simp only [select, Read.allowed_selectOne_bind]
  constructor
  · rintro ⟨_ | src, h, out⟩
    · exact .inl ⟨h, Eq.symm out⟩
    · exact .inr ⟨src, h, out⟩
  · rintro (⟨h, rfl⟩ | ⟨src, h, out⟩)
    · exact ⟨none, h, rfl⟩
    · exact ⟨some src, h, out⟩

/-- Every public world permits exactly the permutations of a ready
successful RETURNING. Each such effect carries the original database
result and counts, including when there are no rows. Proof sketch:
apply the permutation law after eliminating the support and error tests. -/
theorem returned (key : Decision) (r : StatementRun) (db : Database)
    (rows : List (List Value)) (ready : r.ready = true) (ok : r.effect = .ok db)
    (u : World Public) (e : End BelaySqlite.Effect) :
    allowed (emit key ⟨r, some rows⟩) u e ↔
      ∃ ys, ys.Perm rows ∧ e = .value (.rows ys db r.counts) := by
  simp only [emit, ready, Bool.not_true, Bool.false_eq_true, ite_false, ok, Read.allowed_permuteThen]
  have sorted : (sortTie rows).Perm rows := Bags.stableSort_perm _ _
  exact exists_congr fun _ => and_congr
    ⟨fun h => h.trans sorted, fun h => h.trans sorted.symm⟩ eq_comm

/-- At every public world zero replay of a successful RETURNING gives
the sorted sample with its own image and counts. Proof sketch: each
insertion into the output permutation selects position zero. -/
theorem sample (key : Decision) (r : StatementRun) (db : Database)
    (rows : List (List Value)) (ready : r.ready = true) (ok : r.effect = .ok db)
    (u : World Public) :
    replay (world u (fun _ => 0)) (emit key ⟨r, some rows⟩) =
      .value (.rows (sortTie rows) db r.counts) := by
  simp only [emit, ready, Bool.not_true, Bool.false_eq_true, ite_false, ok, Read.replay_permuteThen]
  rfl

/-- With any delivery order, publishing a ready RETURNING leaves the
same connection as publishing a completion from the same write.
Proof sketch: every allowed effect has the same image and counts, and
the connection update ignores the delivered values. -/
theorem returned_state (key : Decision) (r : StatementRun) (db : Database)
    (rows : List (List Value)) (ready : r.ready = true) (ok : r.effect = .ok db)
    (u : World Public) (result : BelaySqlite.Effect) (c : BelaySqlite.Connection)
    (path : allowed (emit key ⟨r, some rows⟩) u (.value result)) :
    (c.publish result).2 = (c.publish (.done db r.counts)).2 := by
  obtain ⟨_, _, h⟩ := (returned key r db rows ready ok u _).mp path
  cases h
  rfl

/-- A ready write failing with a translated error emits only that
error, the reached image and its counts, regardless of the requested
RETURNING projection. Proof sketch: evaluate the error branch. -/
theorem failed (key : Decision) (change : Change) (db : Database) (reason : ExecutionError)
    (error : RuntimeError) (ready : change.run.ready = true)
    (stop : change.run.effect = .error (reason, db)) (code : failure reason = some error) :
    emit key change = .ret (.error error db change.run.counts) := by
  simp [emit, ready, stop, code]

/-- For every complete listing without write rules the consumer sees
all the original runs in order. Proof sketch: evaluate the coverage gate. -/
theorem complete_branches (ids : Option (List Int)) (runs : List (Option StatementRun))
    (all : complete ids runs = true) : branches false ids runs = runs := by
  simp [branches, all]

/-- At every incomplete rule-free step the first choice stops. A
specific run remains available exactly when it was listed and passes
its own support, effect and transfer checks. Proof sketch: reduce the
coverage test and characterize membership of the filtered tail. -/
theorem incomplete_branches (ids : Option (List Int)) (runs : List (Option StatementRun))
    (partialListing : complete ids runs = false) (r : StatementRun) :
    (branches false ids runs).head? = some none ∧
    (some r ∈ branches false ids runs ↔ some r ∈ runs ∧
      r.ready = true ∧ r.effect.isModeled = true ∧ transfer ids r = true) := by
  simp [branches, partialListing, and_assoc]

end BelaySqlite.Write
