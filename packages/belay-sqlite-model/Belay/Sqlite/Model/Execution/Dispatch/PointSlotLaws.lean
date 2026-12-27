module

public import Belay.Sqlite.Model.Execution.Dispatch.RowReads
public import Belay.Sqlite.Model.Query
public import Belay.Sqlite.Model.Execution.Dispatch.ProbeLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Footprints
import all Belay.Sqlite.Model.Execution.Dispatch.RowReads

public section

set_option doc.verso true

/-! Relate the recognized rowid test to ordinary expression evaluation. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every expression, context and integer key, if
{name}`Expr.pointConstant` returns this key then {name}`Expr.PointValue`
holds. Rejected expressions give no guarantee. The value is fault-free
on every row. Proof sketch: only literals and bound parameters pass. -/
theorem Expr.pointConstant_sound {e : Expr} {ctx : EvalContext} {k : Int}
    (seen : e.pointConstant ctx.parameters = some k) : e.PointValue ctx k := by
  cases e <;> simp [pointConstant] at seen
  · split at seen <;> try contradiction
    simp at seen
    subst k
    exact Expr.literal_point ..
  · split at seen <;> simp at seen
    obtain ⟨_, rfl⟩ := seen
    exact Expr.parameter_point (by assumption)

/-- For every query and context, a recognized signed key gives the
ordinary point predicate in either operand order. A rejected filter
imposes no condition. Proof sketch: inspect the two column tests. -/
theorem Query.pointKey_sound {q : Query} {ctx : EvalContext} {width : Nat} {k : Int}
    (seen : q.pointKey ctx.parameters width = some k) : q.PointFilter ctx width k := by
  unfold pointKey at seen
  split at seen <;> try contradiction
  rename_i a b col filter
  split at seen
  · rename_i eq
    exact ⟨b, col, Expr.pointConstant_sound seen, .inl (by rw [filter, eq_of_beq eq])⟩
  · split at seen <;> try contradiction
    rename_i eq
    exact ⟨a, col, Expr.pointConstant_sound seen, .inr (by rw [filter, eq_of_beq eq])⟩

/-- For every query, context, width, slot and valid assignment,
assume {name}`Query.pointSlot` returns the slot and
{name}`RowGroup.countProbes` returns a list. For each probed group
there is an original signed key satisfying {name}`Query.PointFilter`
whose natural projection is the slot. Its witness has at most one
matching row and every residual order has the identical matching rows.
There is no claim if recognition or probing fails.

Proof sketch: recover the signed integer before conversion. Distinct
witness keys bound the answer length for natural keys. Negative keys
cannot occur. The probe law gives equality for every residual order. -/
theorem Query.pointSlot_rows {q : Query} {ctx : EvalContext} {width slot : Nat}
    {g : RowGroup} (valid : g.assignment.Valid)
    (seen : q.pointSlot ctx.parameters width = some slot)
    {s : SqliteSystem} {budget count : Nat} {results : List (SqliteSystem × RowGroup)}
    (ok : g.countProbes s slot budget = (count, some results))
    {next : SqliteSystem × RowGroup} (mem : next ∈ results) :
    ∃ k : Int, k.toNat = slot ∧ q.PointFilter ctx width k ∧
      (ReadRequirement.atKey k next.2.assignment.witness).length ≤ 1 ∧
      ∀ values, values.Perm next.2.assignment.pool →
        ReadRequirement.atKey k (RowAssignment.witness { next.2.assignment with pool := values }) =
          ReadRequirement.atKey k next.2.assignment.witness := by
  obtain ⟨k, hit, rfl⟩ := Option.map_eq_some_iff.mp seen
  refine ⟨k, rfl, pointKey_sound hit, ?_, fun _ perm => RowGroup.countProbes_atKey valid ok mem perm⟩
  obtain ⟨v, _, answer, _, _, spec⟩ := RowGroup.countProbes_member valid ok mem
  have base := RowAssignment.witness_realizes v
  cases k with
  | ofNat n =>
    have key := ((spec _).mp base).2
    erw [RowAssignment.witness_atKey _ (by simpa [Function.comp_def] using v.distinct base) key]
    cases answer <;> simp
  | negSucc n =>
    have absent : ReadRequirement.atKey (.negSucc n) next.2.assignment.witness = [] := by
      simp [ReadRequirement.atKey, RowAssignment.witness, List.filter_map, Function.comp_def]
    simp [absent]

/-- For every plain single inner rowid scan with literal limits,
assume a successful {name}`Query.pointKey` at the common payload width
and successful table lookups. If at most one row matches and that list
agrees in both frames, {name}`Query.InsertReads` holds with no nested
queries and those parameters. No claim follows for failed premises.
Proof sketch: the rowid source excludes raw record transfer. The signed
filter works for every clock and counter value, so {name}`Query.point_attempts`
supplies all streaming and buffered orders. -/
theorem Query.point_insertReads (q : Query) (params : List Value) (first second : Database)
    {pos width : Nat} {k : Int} {a b : Table}
    (src : q.sources = [⟨.inner, .rowidTable pos, none⟩])
    (key : q.pointKey params width = some k) (plain : q.compound = none)
    (limit : q.limitParameter = none) (offset : q.offsetParameter = none)
    (left : first.table pos = some a) (right : second.table pos = some b)
    (wide : ∀ r ∈ a.rows, r.values.length = width)
    (other : ∀ r ∈ b.rows, r.values.length = width)
    (short : (a.rows.filter fun r => r.rowid == k).length ≤ 1)
    (equal : (a.rows.filter fun r => r.rowid == k) = (b.rows.filter fun r => r.rowid == k)) :
    q.InsertReads [] params second first := by
  refine ⟨by simp, ?_, ?_⟩
  · intro mode slot cond single
    simp [src] at single
  · intro clock counts stream
    symm
    apply q.point_attempts _ first second src _ plain limit offset left right wide other short equal stream
    apply Query.pointKey_sound
    simpa only [statementContext_parameters] using key

end Belay.Sqlite.Model.Resolved
