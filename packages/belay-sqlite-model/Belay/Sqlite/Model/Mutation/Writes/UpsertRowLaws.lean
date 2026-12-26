module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedRowLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.UpsertConstraintLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! Where the rows of an upsert come from (ADR 0022, D3, slice 4). A row of an INSERT with
{lit}`ON CONFLICT` clauses or conflict algorithms ({lit}`LiteralData.upsertRow`) keeps the table, or it
stores a table that passed {lit}`LiteralData.checkedRow`. That table has the entry of the table, and
each of its rows is a row of the table, the proposed row, or the changed row of a {lit}`DO UPDATE`.
{lit}`LiteralData.UpsertOrigin` names these three cases, so the proofs of the table atoms read the
cells of a row from its origin. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- The row comes from the table, the proposed row or a {lit}`DO UPDATE` of an upsert: for the
given context, clauses, table, proposed row and row, at least one of these holds:
* the row is a row of the table;
* the row is the proposed row;
* the row is the changed row of a {lit}`DO UPDATE`: there is a row of the table, and a clause of
  the clauses with the assignments of an update action, such that the row is {name}`movedRowid` of
  {name}`assignFrom` of the assignments over the existing row followed by the proposed row, and the
  row has no refused rowid alias cell ({name}`aliasCellMismatch`). -/
def UpsertOrigin (context : Resolved.EvalContext) (clauses : List Resolved.ConflictClause) (table : Table)
    (proposed row : Row) : Prop :=
  row ∈ table.rows ∨ row = proposed ∨
    ∃ existing ∈ table.rows, ∃ assignments, (∃ clause ∈ clauses, ∃ filter, clause.action = .update assignments filter) ∧
      row = movedRowid table.shape.rowidAlias (assignFrom context table.shape.columns assignments
        (existing.values ++ proposed.values) existing) ∧ aliasCellMismatch table.shape.rowidAlias row = false

/-- For every keys, clauses, table, proposed row, clause and existing row: if
{name}`handlingClause` gives the clause with the row, the clause is one of the clauses and the row
is a row of the table. Proof sketch: the clause comes from {lit}`List.findSome?` of the clauses, and
the row from {lit}`List.find?` of the rows. -/
theorem handlingClause_mem {keys : List UniqueKey} {clauses : List Resolved.ConflictClause} {table : Table}
    {proposed existing : Row} {clause : Resolved.ConflictClause}
    (found : handlingClause keys clauses table proposed = some (clause, existing)) :
    clause ∈ clauses ∧ existing ∈ table.rows := by
  unfold handlingClause at found
  obtain ⟨before, chosen, after, split, mapped, _⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨row, conflicting, same⟩ := Option.map_eq_some_iff.mp mapped
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  refine ⟨by rw [split]; simp, ?_⟩
  unfold conflictingRow at conflicting
  exact List.mem_of_find?_eq_some conflicting

/-- For every keys, algorithms, tables, proposed row and written row: if {name}`insertChecked`
succeeds with a table, that table is the input table, or it has the entry of the input table,
passed {name}`constraints` and {name}`rowidsDistinct`, and each of its rows is a row of the input
table or the proposed row. Proof sketch: a blocking key fails or keeps the table
({name}`failedConstraint_ok`); otherwise the table is the one that {name}`checkedRow` passed, the
rows without those that REPLACE removed, and the proposed row. -/
theorem insertChecked_cases {keys : List UniqueKey} {algorithms : List ConflictAlgorithm} {table next : Table}
    {proposed : Row} {written : Option Row} (ok : insertChecked keys algorithms table proposed = .ok (next, written)) :
    next = table ∨ (next.shape = table.shape ∧ (constraints keys next && rowidsDistinct next) = true ∧
      ∀ row ∈ next.rows, row ∈ table.rows ∨ row = proposed) := by
  unfold insertChecked at ok
  split at ok
  · exact .inl (failedConstraint_ok ok)
  · obtain ⟨same, passed⟩ := checkedRow_passed ok
    refine .inr ⟨by rw [same]; rfl, same ▸ passed, fun row member => ?_⟩
    rw [same] at member
    rcases List.mem_append.mp member with kept | added
    · exact .inl (List.mem_filter.mp kept).1
    · exact .inr (List.mem_singleton.mp added)

/-- For every context, keys, table, assignments, filter, existing row, proposed row and written row:
if {name}`updateExisting` succeeds with a table, that table is the input table, or it has the entry
of the input table, passed {name}`constraints` and {name}`rowidsDistinct`, and each of its rows is a
row of the input table or the changed row (the {name}`movedRowid` of the {name}`assignFrom` over the
existing row followed by the proposed row) without a refused rowid alias cell. Proof sketch: a
filter that is not true keeps the table, a refused alias fails, and otherwise the table is the one
that {name}`checkedRow` passed, with one row replaced by the changed row. -/
theorem updateExisting_cases {context : Resolved.EvalContext} {keys : List UniqueKey} {table next : Table}
    {assignments : List (Nat × Resolved.Expr)} {filter : Option Resolved.Expr} {existing proposed : Row}
    {written : Option Row} (ok : updateExisting context keys table assignments filter existing proposed = .ok (next, written)) :
    next = table ∨ (next.shape = table.shape ∧ (constraints keys next && rowidsDistinct next) = true ∧
      ∀ row ∈ next.rows, row ∈ table.rows ∨
        (row = movedRowid table.shape.rowidAlias (assignFrom context table.shape.columns assignments
          (existing.values ++ proposed.values) existing) ∧ aliasCellMismatch table.shape.rowidAlias row = false)) := by
  unfold updateExisting at ok
  dsimp only at ok
  split at ok
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ok.1.symm
  · split at ok
    · simp at ok
    · rename_i _ clear
      obtain ⟨same, passed⟩ := checkedRow_passed ok
      refine .inr ⟨by rw [same]; rfl, same ▸ passed, fun row member => ?_⟩
      rw [same] at member
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      by_cases hit : (old.rowid == existing.rowid) = true
      · exact .inr ⟨by simp [hit], by simpa [hit] using clear⟩
      · exact .inl (by simpa [hit] using oldMember)

/-- For every context, keys, policy, clauses, table, values and written row: if {name}`upsertRow`
succeeds with a table, that table is the input table, or it has the entry of the input table,
passed {name}`constraints` and {name}`rowidsDistinct`, and each of its rows comes from the table, the
proposed row or a {lit}`DO UPDATE` ({name}`UpsertOrigin`). Proof sketch: each branch fails, keeps the
table ({name}`failedConstraint_ok`, DO NOTHING), or stores a table of {name}`insertChecked_cases` or
{name}`updateExisting_cases`; the row and the clause of a {lit}`DO UPDATE` come from
{name}`handlingClause_mem`. -/
theorem upsertRow_cases {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table next : Table} {values : List Value} {written : Option Row}
    (ok : upsertRow context keys policy clauses table values = .ok (next, written)) :
    next = table ∨ (next.shape = table.shape ∧ (constraints keys next && rowidsDistinct next) = true ∧
      ∀ row ∈ next.rows, UpsertOrigin context clauses table (proposedRow table values) row) := by
  unfold upsertRow at ok
  split at ok
  · simp at ok
  · dsimp only at ok
    split at ok
    · exact .inl (failedConstraint_ok ok)
    · split at ok
      · exact .inl (failedConstraint_ok ok)
      · split at ok
        · exact .inl (failedConstraint_ok ok)
        · split at ok
          · rcases insertChecked_cases ok with same | ⟨shape, passed, rows⟩
            · exact .inl same
            · exact .inr ⟨shape, passed, fun row member => (rows row member).imp id .inl⟩
          · rename_i clause existing found
            split at ok
            · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
              exact .inl ok.1.symm
            · rename_i assignments filter action
              obtain ⟨inClauses, inRows⟩ := handlingClause_mem found
              rcases updateExisting_cases ok with same | ⟨shape, passed, rows⟩
              · exact .inl same
              · refine .inr ⟨shape, passed, fun row member => ?_⟩
                rcases rows row member with old | ⟨moved, aliased⟩
                · exact .inl old
                · exact .inr (.inr ⟨existing, inRows, assignments, ⟨clause, inClauses, filter, action⟩, moved, aliased⟩)

/-- For every alias and row: if {name}`movedRowid` of the row has no refused alias cell
({name}`aliasCellMismatch`), it is aliased. This is the case of the changed row of a
{lit}`DO UPDATE`. Proof sketch: without an alias nothing is required; with one, the cell is an
integer, and {name}`movedRowid_aliased` gives the rowid. -/
theorem movedRowid_aliased_of_accepted (alias : Option Nat) (base : Row)
    (accepted : aliasCellMismatch alias (movedRowid alias base) = false) :
    (movedRowid alias base).Aliased alias := by
  rw [Row.Aliased_iff]
  rcases alias with _ | position
  · intro position same; cases same
  · have values := movedRowid_values (some position) base
    cases h : base.values[position]? with
    | none => simp [aliasCellMismatch, values, h] at accepted
    | some value =>
      cases value with
      | integer rowid => exact (Row.Aliased_iff _ _).mp (movedRowid_aliased rfl h)
      | null => simp [aliasCellMismatch, values, h] at accepted
      | real _ => simp [aliasCellMismatch, values, h] at accepted
      | text _ => simp [aliasCellMismatch, values, h] at accepted
      | blob _ => simp [aliasCellMismatch, values, h] at accepted


/-! The cells of an upsert row and the atoms "rows wide", "rows stored" and "rows aliased" (ADR 0022,
D3, slice 4). A row of the table after an upsert row has one of three origins
({lit}`LiteralData.UpsertOrigin`): a row of the table, the proposed row, or the changed row of a
{lit}`DO UPDATE`. The laws of {lit}`AdmittedCellLaws` and {lit}`AdmittedUpdateRowLaws` give each atom for
each origin. -/


/-- For every context, clauses, table, supplied cells and row: if the rows of the table are wide, the
supplied cells have one cell for each column, and the row comes from the table, the proposed row or a
{lit}`DO UPDATE` ({name}`UpsertOrigin`), the row is wide. Proof sketch: the proposed row has the
cells of {name}`newCells` ({name}`newCells_length`); a changed row keeps the width of the row that it
changes ({name}`assignFrom_length`, {name}`movedRowid_values`). -/
theorem upsertOrigin_wide {context : Resolved.EvalContext} {clauses : List Resolved.ConflictClause} {table : Table}
    {values : List Value} {row : Row} (wide : table.RowsWide) (supplied : values.length = table.shape.columns.length)
    (origin : UpsertOrigin context clauses table (proposedRow table values) row) :
    row.values.length = table.shape.columns.length := by
  rw [Table.rowsWide_iff_forall] at wide
  rcases origin with old | rfl | ⟨existing, member, assignments, _, rfl, _⟩
  · exact wide row old
  · rw [proposedRow, newCells_length]
    exact supplied
  · rw [movedRowid_values, assignFrom_length]
    exact wide existing member

/-- For every context, clauses, table, supplied cells and row: if the rows of the table are stored, the
table passes {name}`aliasReady`, each supplied cell with a column satisfies {name}`Value.Stored` for
that column, and the row comes from the table, the proposed row or a {lit}`DO UPDATE`
({name}`UpsertOrigin`), the row is stored. Proof sketch: {name}`newCells_stored` applies
to the proposed row. A changed row is stored by {name}`assignFrom_stored` and
{name}`movedRowid` keeps its cells. -/
theorem upsertOrigin_stored {context : Resolved.EvalContext} {clauses : List Resolved.ConflictClause} {table : Table}
    {values : List Value} {row : Row} (stored : table.RowsStored) (ready : aliasReady table.shape = true)
    (supplied : ∀ (position : Nat) (column : CatalogColumn) (value : Value),
      table.shape.columns[position]? = some column → values[position]? = some value →
        Value.Stored column.affinity value)
    (origin : UpsertOrigin context clauses table (proposedRow table values) row) :
    row.Stored table.shape.columns := by
  rw [Table.RowsStored_iff_forall] at stored
  rw [Row.Stored_iff]
  rcases origin with old | rfl | ⟨existing, member, assignments, _, rfl, _⟩
  · exact (Row.Stored_iff _ _).mp (stored row old)
  · intro position column value atColumn atCell
    rw [proposedRow] at atCell
    exact newCells_stored ready supplied position column value atColumn atCell
  · intro position column value atColumn atCell
    rw [movedRowid_values] at atCell
    have assigned := assignFrom_stored context table.shape.columns assignments
      (existing.values ++ (proposedRow table values).values) (stored existing member)
    exact (Row.Stored_iff _ _).mp assigned position column value atColumn atCell

/-- For every context, clauses, table, supplied cells and row: if the rows of the table are aliased, the
column of the rowid alias is not generated, the supplied cells have one cell for each column, and the row
comes from the table, the proposed row or a {lit}`DO UPDATE` ({name}`UpsertOrigin`), the row is aliased.
Proof sketch: the proposed row has the rowid of its alias cell ({name}`newCells_aliased`); a changed row
has no refused alias cell, so {name}`movedRowid_aliased_of_accepted` applies. -/
theorem upsertOrigin_aliased {context : Resolved.EvalContext} {clauses : List Resolved.ConflictClause} {table : Table}
    {values : List Value} {row : Row} (aliased : table.RowsAliased)
    (ungenerated : ∀ position, table.shape.rowidAlias = some position →
      ∃ column, table.shape.columns[position]? = some column ∧ column.generated = none)
    (supplied : values.length = table.shape.columns.length)
    (origin : UpsertOrigin context clauses table (proposedRow table values) row) :
    row.Aliased table.shape.rowidAlias := by
  rw [Table.RowsAliased_iff_forall] at aliased
  rcases origin with old | rfl | ⟨existing, member, assignments, _, rfl, accepted⟩
  · exact aliased row old
  · rw [Row.Aliased_iff]
    intro position alias
    rw [proposedRow]
    exact newCells_aliased ungenerated supplied position alias
  · exact movedRowid_aliased_of_accepted _ _ accepted


/-! The rows of an upsert and the table atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4). An
INSERT with {lit}`ON CONFLICT` clauses or conflict algorithms stores the table that the last reached
row left, or the table before the failed row ({lit}`LiteralData.upsertSummary`). So an atom holds for
that table when each row keeps it. {lit}`upsertSummary_atom` is the induction over the rows, and the
laws for one row read the atom from {lit}`LiteralData.UpsertOrigin`. -/


/-- For every atom of tables, context, keys, policy and clauses, and every test of the queue of rows
still to run ({lit}`queued`): if each row that runs from a table with the atom and the test, and
succeeds, leaves a table with the same entry, the atom, and the test for the rest of the queue (the
step), then the {name}`upsertSummary` of the {name}`upsertSteps` of a queue with the test over a table with
the atom has the atom, with the same entry. The table is the final table when the rows succeed, and the
table before the failed row when a row fails. Proof sketch: induction on the queue; a row that fails
leaves the table, and a row that succeeds leaves a table to which the step and the induction apply. -/
theorem upsertSummary_atom {atom : Table → Prop} (context : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause)
    (queued : List (List Value) → Table → Prop)
    (step : ∀ (table next : Table) (values : List Value) (rest : List (List Value)) (written : Option Row),
      atom table → queued (values :: rest) table →
      upsertRow context keys policy clauses table values = .ok (next, written) →
      next.shape = table.shape ∧ atom next ∧ queued rest next) :
    ∀ (queue : List (List Value)) (table : Table), atom table → queued queue table →
      match upsertSummary table (upsertSteps context keys policy clauses table queue) with
      | .ok (final, _) => final.shape = table.shape ∧ atom final
      | .error (_, reached, _) => reached.shape = table.shape ∧ atom reached
  | [], _, holds, _ => ⟨rfl, holds⟩
  | values :: rest, table, holds, ahead => by
    simp only [upsertSteps, upsertSummary]
    cases result : upsertRow context keys policy clauses table values with
    | error reason => exact ⟨rfl, holds⟩
    | ok pair =>
      obtain ⟨next, written⟩ := pair
      have kept := step table next values rest written holds ahead result
      have later := upsertSummary_atom context keys policy clauses queued step rest next kept.2.1 kept.2.2
      dsimp only
      rcases summary : upsertSummary next (upsertSteps context keys policy clauses next rest) with
        ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp only [summary] at later ⊢ <;> exact ⟨later.1.trans kept.1, later.2⟩

/-- For every context, keys, policy, clauses, tables, values and written row: a successful
{name}`upsertRow` gives a table with the same entry. Proof sketch: the table is kept, or it has the entry
({name}`upsertRow_cases`). -/
theorem upsertRow_shape {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table next : Table} {values : List Value} {written : Option Row}
    (run : upsertRow context keys policy clauses table values = .ok (next, written)) : next.shape = table.shape := by
  rcases upsertRow_cases run with same | ⟨shape, _, _⟩
  · subst same; rfl
  · exact shape

/-- For every row test, table, supplied cells and result: if each row of the table passes the test for the
entry of the table, and each origin of a row ({name}`UpsertOrigin`) passes it, a successful
{name}`upsertRow` gives a table with the same entry whose rows pass the test. Proof sketch: the table is
kept, or each of its rows has an origin ({name}`upsertRow_cases`). -/
theorem upsertRow_rowsOk (ok : CatalogTable → Row → Prop) {context : Resolved.EvalContext} {keys : List UniqueKey}
    {policy : Resolved.ConflictPolicy} {clauses : List Resolved.ConflictClause} {table next : Table}
    {values : List Value} {written : Option Row} (good : ∀ row ∈ table.rows, ok table.shape row)
    (origin : ∀ row, UpsertOrigin context clauses table (proposedRow table values) row → ok table.shape row)
    (run : upsertRow context keys policy clauses table values = .ok (next, written)) :
    next.shape = table.shape ∧ ∀ row ∈ next.rows, ok next.shape row := by
  rcases upsertRow_cases run with same | ⟨shape, _, rows⟩
  · subst same
    exact ⟨rfl, good⟩
  · exact ⟨shape, fun row member => by rw [shape]; exact origin row (rows row member)⟩

/-- For every table with distinct rowids and a successful {name}`upsertRow`: the table has the same entry and
distinct rowids. Proof sketch: the table is kept, or it passed {name}`rowidsDistinct`
({name}`upsertRow_cases`). -/
theorem upsertRow_distinct {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table next : Table} {values : List Value} {written : Option Row}
    (distinct : table.RowidsDistinct) (run : upsertRow context keys policy clauses table values = .ok (next, written)) :
    next.shape = table.shape ∧ next.RowidsDistinct := by
  rcases upsertRow_cases run with same | ⟨shape, passed, _⟩
  · subst same
    exact ⟨rfl, distinct⟩
  · exact ⟨shape, passed_rowidsDistinct passed⟩

/-- For every context, keys, policy, clauses, tables, values, rest of the queue and written row: if the
reached rows ({name}`upsertSteps`) of the queue are bounded ({name}`upsertBounded`), and the first row runs
to a next table, then the next table has rowids in range, and the reached rows of the rest of the queue
over it are bounded. Proof sketch: unfold {name}`upsertBounded` for the first step and for the rest; the
first step contributes the test of its next table. -/
theorem upsertBounded_step {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {current next : Table} {values : List Value}
    {rest : List (List Value)} {written : Option Row}
    (run : upsertRow context keys policy clauses current values = .ok (next, written))
    (bounded : upsertBounded (upsertSteps context keys policy clauses current (values :: rest)) = true) :
    next.RowidsInRange ∧ upsertBounded (upsertSteps context keys policy clauses next rest) = true := by
  simp only [upsertSteps, run, upsertBounded, List.all_cons, Bool.and_eq_true] at bounded ⊢
  refine ⟨?_, bounded.2⟩
  simpa only [Table.rowidsInRange_iff_forall, validRowid_iff, List.all_eq_true, boundedInteger_iff] using bounded.1.2

end LiteralData
/-- UPSERT summarizes exactly the steps produced for its input rows.
Proof sketch: unfold the top-level run. -/
theorem LiteralData.upsertRun_eq (context : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause)
    (table : Table) (rows : List (List Value)) :
    LiteralData.upsertRun context keys policy clauses table rows =
      LiteralData.upsertSummary table (LiteralData.upsertSteps context keys policy clauses table rows) := by rfl

end Belay.Sqlite.Model
