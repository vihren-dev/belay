module

public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedCellLaws
import Belay.Sqlite.Model.Mutation.Writes.InsertProductionLaws
import Belay.Sqlite.Model.Values.Scalar.FunctionLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation

public section

set_option doc.verso true

/-! The rows of a plain INSERT (ADR 0022, D3, slice 4): what {lit}`LiteralData.inserted` keeps of
the atoms "rows wide", "rows stored" and "rows aliased". The table after the INSERT has the rows of
the table and one new row for each supplied row of cells. The cells of a new row are
{lit}`LiteralData.newCells` of the supplied cells and the rowid of the new row, so the cell laws of
{lit}`AdmittedCellLaws` give the atoms. "Rowids in range" is not here: the support check of the
INSERT reads it from the table after the INSERT. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- For every table and supplied rows, each row of {name}`inserted` is a row of the table, or its
cells are {name}`newCells` of some supplied row of cells and the rowid of the row. Proof sketch:
induction on the supplied rows; one {name}`insertRow` appends a row of that form to the rows and
changes no other part of the table, and {name}`newCells` reads only the entry of the table. -/
theorem inserted_rows_cases (table : Table) (rows : List (List Value)) :
    ∀ row ∈ (inserted table rows).rows,
      row ∈ table.rows ∨ ∃ values ∈ rows, row.values = newCells table values row.rowid := by
  induction rows generalizing table with
  | nil => intro row member; exact .inl member
  | cons first rest induction =>
    intro row member
    rcases induction (insertRow table first) row member with old | ⟨values, supplied, cells⟩
    · rcases List.mem_append.mp old with old | appended
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp appended
        exact .inr ⟨first, List.mem_cons_self .., rfl⟩
    · exact .inr ⟨values, List.mem_cons_of_mem _ supplied, cells⟩

/-- For every table and supplied rows: if the rows of the table are wide, and each supplied row has
one cell for each column, the rows of {name}`inserted` are wide. Proof sketch: a new row has as many
cells as the supplied row ({name}`newCells_length`). -/
theorem inserted_wide {table : Table} {rows : List (List Value)} (wide : table.RowsWide)
    (supplied : ∀ values ∈ rows, values.length = table.shape.columns.length) : (inserted table rows).RowsWide := by
  rw [Table.rowsWide_iff_forall]
  intro row member
  rw [inserted_shape]
  rcases inserted_rows_cases table rows row member with old | ⟨values, mem, cells⟩
  · exact wide.length_eq old
  · rw [cells, newCells_length]
    exact supplied values mem

/-- For every table and supplied rows: if the rows of the table are stored, the table passes
{name}`aliasReady`, and each supplied cell with a column satisfies {name}`Value.Stored` for
that column, the rows of {name}`inserted` are stored. Proof sketch: {name}`newCells_stored` for a new row. -/
theorem inserted_stored {table : Table} {rows : List (List Value)} (stored : table.RowsStored)
    (ready : aliasReady table.shape = true)
    (supplied : ∀ values ∈ rows, ∀ (position : Nat) (column : CatalogColumn) (value : Value),
      table.shape.columns[position]? = some column → values[position]? = some value →
        Value.Stored column.affinity value) :
    (inserted table rows).RowsStored := by
  rw [Table.RowsStored_iff_forall]
  intro row member
  rw [inserted_shape]
  rcases inserted_rows_cases table rows row member with old | ⟨values, mem, cells⟩
  · exact (Table.RowsStored_iff_forall _).mp stored row old
  · rw [Row.Stored_iff]
    intro position column value atColumn atCell
    rw [cells] at atCell
    exact newCells_stored ready (supplied values mem) position column value atColumn atCell

/-- For every table and supplied rows: if the rows of the table are aliased, the column of the rowid
alias is not generated, and each supplied row has one cell for each column, the rows of
{name}`inserted` are aliased. Proof sketch: {name}`newCells_aliased` for a new row. -/
theorem inserted_aliased {table : Table} {rows : List (List Value)} (aliased : table.RowsAliased)
    (ungenerated : ∀ position, table.shape.rowidAlias = some position →
      ∃ column, table.shape.columns[position]? = some column ∧ column.generated = none)
    (supplied : ∀ values ∈ rows, values.length = table.shape.columns.length) :
    (inserted table rows).RowsAliased := by
  rw [Table.RowsAliased_iff_forall]
  intro row member
  rw [inserted_shape]
  rcases inserted_rows_cases table rows row member with old | ⟨values, mem, cells⟩
  · exact (Table.RowsAliased_iff_forall _).mp aliased row old
  · rw [Row.Aliased_iff]
    intro position alias
    rw [cells]
    exact newCells_aliased ungenerated (supplied values mem) position alias


/-! The rows of an UPDATE (ADR 0022, D3, slice 4): what {lit}`LiteralData.assignFrom` and
{lit}`LiteralData.movedRowid` keep of the atoms "rows wide", "rows stored" and "rows aliased".
An UPDATE sets the cells of the assigned positions to values stored with the affinity of their
column, computes the generated columns, and then moves the row to the rowid of its alias cell. So
the width stays, the stored form stays, and the alias cell is the rowid when the cell is an
integer, which {lit}`LiteralData.updateMismatch` checks for an assigned alias. The statement
theorems use these laws for UPDATE, and the {lit}`DO UPDATE` of an upsert uses them for its
changed row. -/


/-- For every property of cells, assignments, context, columns and cells, and start list of
values: if the start list has the property, and setting the stored value of an assignment at its
position keeps it, the fold of the assignments of {name}`assignFrom` over the start list has it.
Proof sketch: {name}`foldl_invariant` over the assignments. -/
theorem assignments_invariant (property : List Value → Prop) (context : Resolved.EvalContext)
    (columns : List CatalogColumn) (assignments : List (Nat × Resolved.Expr)) (cells start : List Value)
    (good : property start)
    (keeps : ∀ values position expression, (position, expression) ∈ assignments → property values →
      property (values.set position (Value.store (positionAffinity columns position) (expression.eval context cells)))) :
    property (assignments.foldl (fun values (position, expression) =>
      values.set position (Value.store (positionAffinity columns position) (expression.eval context cells))) start) :=
  foldl_invariant property _ assignments start good fun values element member same => by
    obtain ⟨position, expression⟩ := element
    exact keeps values position expression member same

/-- For every affinity and integer, {name}`rewriteCell` preserves
that integer. Proof sketch: only a REAL can change. -/
theorem rewriteCell_integer (affinity : Affinity) (n : Int) :
    rewriteCell affinity (.integer n) = .integer n := by
  cases affinity <;> rfl

/-- At every affinity other than NUMERIC, {name}`rewriteCell` preserves
every value. Proof sketch: split by affinity, excluding NUMERIC. -/
theorem rewriteCell_of_other {affinity : Affinity} (h : affinity ≠ .numeric) (v : Value) :
    rewriteCell affinity v = v := by
  cases affinity <;> first | rfl | contradiction

/-- For any affinity and {name}`Value.Stored` cell, {name}`rewriteCell`
gives exactly the ordinary write result. Proof sketch: the only case
that needs conversion is a NUMERIC REAL. All other cells are normalized. -/
theorem rewriteCell_stored {affinity : Affinity} {value : Value}
    (stored : Value.Stored affinity value) :
    rewriteCell affinity value = Value.store affinity value := by
  rcases stored with fixed | ⟨rfl, _, rfl⟩
  · cases affinity <;> cases value <;> first | rfl | exact Eq.symm fixed
  · rfl

/-- For every context, columns, assignments, cells and row, {name}`assignFrom` keeps the number of
cells of the row. Proof sketch: setting a cell keeps the length, and so does
{name}`generatedCells_length`. -/
theorem assignFrom_length (context : Resolved.EvalContext) (columns : List CatalogColumn)
    (assignments : List (Nat × Resolved.Expr)) (cells : List Value) (row : Row) :
    (assignFrom context columns assignments cells row).values.length = row.values.length := by
  unfold assignFrom
  dsimp only
  rw [generatedCells_length]
  exact assignments_invariant (fun values => values.length = row.values.length) context columns assignments cells
    (normalizeRow columns row.values) (by simp [normalizeRow]) fun _ _ _ _ same => by simp [same]

/-- For every context, columns, assignments, cells and row: if the row satisfies {name}`Row.Stored`
for the columns, the row produced by {name}`assignFrom` does too. No condition on the width or on
the columns of the assigned positions is needed. Proof sketch: {name}`rewriteCell_stored` normalizes existing cells. An assigned cell is stored with
the affinity of the column at its position. This gives {name}`Value.Stored` by
{name}`Value.stored_store`. A position without a column imposes nothing. The generated
columns satisfy {name}`generatedCells_stored`. -/
theorem assignFrom_stored (context : Resolved.EvalContext) (columns : List CatalogColumn)
    (assignments : List (Nat × Resolved.Expr)) (cells : List Value) {row : Row} (stored : row.Stored columns) :
    (assignFrom context columns assignments cells row).Stored columns := by
  rw [Row.Stored_iff] at stored ⊢
  unfold assignFrom
  refine generatedCells_stored ?_
  refine assignments_invariant (fun values => ∀ (position : Nat) (column : CatalogColumn) (value : Value),
    columns[position]? = some column → values[position]? = some value → Value.Stored column.affinity value)
    context columns assignments cells (normalizeRow columns row.values) ?_ ?_
  · intro i c v hc hv
    simp only [normalizeRow, List.getElem?_mapIdx, positionAffinity, hc, Option.map_some,
      Option.getD_some] at hv
    obtain ⟨old, found, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [rewriteCell_stored (stored i c old hc found)]
    exact Value.stored_store _ _
  intro values changed expression _ good position column value atColumn atCell
  by_cases same : changed = position
  · subst same
    rcases Nat.lt_or_ge changed values.length with below | above
    · rw [List.getElem?_set_self below, Option.some.injEq] at atCell
      subst atCell
      simp only [positionAffinity, atColumn, Option.map_some, Option.getD_some]
      exact Value.stored_store _ _
    · rw [List.getElem?_eq_none (by simp; omega)] at atCell
      cases atCell
  · rw [List.getElem?_set_ne same] at atCell
    exact good position column value atColumn atCell

/-- For every context, columns, assignments, cells, row and position: if no assignment sets the
position and the column at the position is not generated, the cell of {name}`assignFrom` at the
position is the old cell after {name}`rewriteCell`. Proof sketch: a set at another position keeps the cell, and
{name}`generatedCells_ungenerated` keeps it past the generated columns. -/
theorem assignFrom_unassigned (context : Resolved.EvalContext) (columns : List CatalogColumn)
    (assignments : List (Nat × Resolved.Expr)) (cells : List Value) (row : Row) {position : Nat}
    {column : CatalogColumn} (atColumn : columns[position]? = some column) (ungenerated : column.generated = none)
    (unassigned : ∀ pair ∈ assignments, pair.1 ≠ position) :
    (assignFrom context columns assignments cells row).values[position]? =
      row.values[position]?.map (rewriteCell column.affinity) := by
  unfold assignFrom
  dsimp only
  rw [generatedCells_ungenerated atColumn ungenerated]
  refine assignments_invariant (fun values => values[position]? =
    row.values[position]?.map (rewriteCell column.affinity)) context columns assignments
    cells (normalizeRow columns row.values) (by simp [normalizeRow, positionAffinity, atColumn]) ?_
  intro values changed expression member same
  rw [List.getElem?_set_ne (unassigned _ member)]
  exact same

/-- For every alias and row, {name}`movedRowid` keeps the cells of the row. Proof sketch: it changes
at most the rowid. -/
theorem movedRowid_values (alias : Option Nat) (row : Row) : (movedRowid alias row).values = row.values := by
  unfold movedRowid
  split <;> rfl

/-- For every alias, row and integer: if the cell of the alias is that integer, {name}`movedRowid`
gives the row the integer as its rowid. Proof sketch: the definition, with the cell read. -/
theorem movedRowid_integer {alias : Option Nat} {row : Row} {rowid : Int}
    (cell : alias.bind (row.values[·]?) = some (.integer rowid)) : movedRowid alias row = { row with rowid } := by
  simp [movedRowid, cell]

/-- For every alias, row and integer: if the row has the integer as its alias cell, {name}`movedRowid`
gives a row that is aliased. Proof sketch: the row gets the integer as its rowid, and its cells
stay ({name}`movedRowid_integer`). -/
theorem movedRowid_aliased {alias : Option Nat} {row : Row} {rowid : Int} {position : Nat}
    (found : alias = some position) (cell : row.values[position]? = some (.integer rowid)) :
    (movedRowid alias row).Aliased alias := by
  subst found
  rw [movedRowid_integer (by simpa using cell)]
  rw [Row.Aliased_iff]
  intro other same
  cases same
  simpa using cell

/-- For every aliased row, appending any cells and then applying alias movement
({name}`movedRowid`) keeps the extended row. Without an alias, the premise imposes nothing.
Proof sketch: an existing alias position still contains the original integer
rowid after appending cells, so alias movement writes the same rowid. -/
theorem movedRowid_append (alias : Option Nat) (row : Row) (extra : List Value)
    (aliased : row.Aliased alias) :
    movedRowid alias (row.appendValues extra) = row.appendValues extra := by
  cases alias with
  | none => rfl
  | some position =>
    have cell := (Row.Aliased_iff _ _).mp aliased position rfl
    have below := (List.getElem?_eq_some_iff.mp cell).1
    rw [Row.appendValues_eq]
    simp [movedRowid, List.getElem?_append_left below, cell]

/-- For every context, table, assignments, filter and row {lit}`old` of the table that the filter selects:
if {lit}`old` is aliased, the column of the rowid alias is not generated, and
{name}`updateMismatch` is false, then {name}`movedRowid` of {name}`assign` of {lit}`old` is aliased.
Proof sketch: if no assignment sets the alias, its cell stays the integer rowid
({name}`assignFrom_unassigned`); if one sets it, {name}`updateMismatch` is false only when the cell
is an integer; then {name}`movedRowid_aliased`. -/
theorem assign_aliased {context : Resolved.EvalContext} {table : Table} {assignments : List (Nat × Resolved.Expr)}
    {filter : Option Resolved.Expr} {old : Row} (oldMember : old ∈ table.rows)
    (aliased : old.Aliased table.shape.rowidAlias)
    (ungenerated : ∀ position, table.shape.rowidAlias = some position →
      ∃ column, table.shape.columns[position]? = some column ∧ column.generated = none)
    (accepted : updateMismatch context table assignments filter = false) (chosen : selected context filter old = true) :
    (movedRowid table.shape.rowidAlias (assign context table.shape.columns assignments old)).Aliased
      table.shape.rowidAlias := by
  cases hAlias : table.shape.rowidAlias with
  | none => rw [Row.Aliased_iff]; intro position same; cases same
  | some position =>
    obtain ⟨column, atColumn, none⟩ := ungenerated position hAlias
    have cell : ∃ rowid, (assign context table.shape.columns assignments old).values[position]? =
        some (.integer rowid) := by
      by_cases assigned : assignments.any (·.1 == position) = true
      · unfold updateMismatch at accepted
        simp only [hAlias, assigned, Bool.true_and] at accepted
        have noMatch := List.any_eq_false.mp accepted old oldMember
        cases h : (assign context table.shape.columns assignments old).values[position]? with
        | none => simp [chosen, h] at noMatch
        | some value =>
          cases value with
          | integer rowid => exact ⟨rowid, rfl⟩
          | null => simp [chosen, h] at noMatch
          | real _ => simp [chosen, h] at noMatch
          | text _ => simp [chosen, h] at noMatch
          | blob _ => simp [chosen, h] at noMatch
      · have unassigned : ∀ pair ∈ assignments, pair.1 ≠ position := fun pair member same =>
          assigned (List.any_eq_true.mpr ⟨pair, member, by simp [same]⟩)
        simp only [assign]
        rw [assignFrom_unassigned context table.shape.columns assignments old.values old atColumn none unassigned]
        rw [Row.Aliased_iff] at aliased
        exact ⟨old.rowid, by rw [aliased position hAlias, Option.map_some, rewriteCell_integer]⟩
    obtain ⟨rowid, cell⟩ := cell
    exact movedRowid_aliased rfl cell


/-! The table after an UPDATE and the atoms "rows wide", "rows stored" and "rows aliased" (ADR 0022, D3,
slice 4). {lit}`LiteralData.updated` keeps the rows that the filter does not select and changes the
others with {lit}`LiteralData.assign` and {lit}`LiteralData.movedRowid`, so the laws of
{lit}`AdmittedUpdateRows` for one row give the atoms for the table. "Rowids in range" is read from the
support check of the UPDATE instead. -/


/-- For every context, table, assignments and filter, each row of {name}`updated` is a row of the
table, or it is {name}`movedRowid` of {name}`assign` of a row of the table that the filter selects.
Proof sketch: the rows are the rows of the table, each replaced or kept by the filter. -/
theorem updated_rows_cases (context : Resolved.EvalContext) (table : Table) (assignments : List (Nat × Resolved.Expr))
    (filter : Option Resolved.Expr) :
    ∀ row ∈ (updated context table assignments filter).rows, row ∈ table.rows ∨
      ∃ old ∈ table.rows, selected context filter old = true ∧
        row = movedRowid table.shape.rowidAlias (assign context table.shape.columns assignments old) := by
  intro row member
  simp only [updated, List.mem_map] at member
  obtain ⟨old, oldMember, rfl⟩ := member
  by_cases chosen : selected context filter old = true
  · exact .inr ⟨old, oldMember, chosen, by simp [chosen]⟩
  · exact .inl (by simpa [chosen] using oldMember)

/-- For every context, table, assignments and filter: if the rows of the table are wide, the rows of
{name}`updated` are wide. Proof sketch: a changed row keeps the number of its cells
({name}`assignFrom_length`, {name}`movedRowid_values`). -/
theorem updated_wide {context : Resolved.EvalContext} {table : Table} {assignments : List (Nat × Resolved.Expr)}
    {filter : Option Resolved.Expr} (wide : table.RowsWide) : (updated context table assignments filter).RowsWide := by
  rw [Table.rowsWide_iff_forall] at wide ⊢
  intro row member
  rcases updated_rows_cases context table assignments filter row member with old | ⟨old, oldMember, _, rfl⟩
  · exact wide row old
  · rw [movedRowid_values]
    exact (assignFrom_length context table.shape.columns assignments old.values old).trans (wide old oldMember)

/-- For every context, table, assignments and filter: if the rows of the table are stored, the rows of
{name}`updated` are stored. Proof sketch: a changed row is stored ({name}`assignFrom_stored`), and
{name}`movedRowid` keeps its cells. -/
theorem updated_stored {context : Resolved.EvalContext} {table : Table} {assignments : List (Nat × Resolved.Expr)}
    {filter : Option Resolved.Expr} (stored : table.RowsStored) : (updated context table assignments filter).RowsStored := by
  rw [Table.RowsStored_iff_forall] at stored ⊢
  intro row member
  rcases updated_rows_cases context table assignments filter row member with old | ⟨old, oldMember, _, rfl⟩
  · exact stored row old
  · rw [Row.Stored_iff]
    intro position column value atColumn atCell
    rw [movedRowid_values] at atCell
    exact (Row.Stored_iff _ _).mp (assignFrom_stored context table.shape.columns assignments old.values (stored old oldMember)) position column
      value atColumn atCell

/-- For every context, table, assignments and filter: if the rows of the table are aliased, the column of
the rowid alias is not generated, and no selected row has a refused rowid alias
({name}`updateMismatch` is false), the rows of {name}`updated` are aliased. Proof sketch: a changed row is
aliased by {name}`assign_aliased`. -/
theorem updated_aliased {context : Resolved.EvalContext} {table : Table} {assignments : List (Nat × Resolved.Expr)}
    {filter : Option Resolved.Expr} (aliased : table.RowsAliased)
    (ungenerated : ∀ position, table.shape.rowidAlias = some position →
      ∃ column, table.shape.columns[position]? = some column ∧ column.generated = none)
    (accepted : updateMismatch context table assignments filter = false) :
    (updated context table assignments filter).RowsAliased := by
  rw [Table.RowsAliased_iff_forall] at aliased ⊢
  intro row member
  rcases updated_rows_cases context table assignments filter row member with old | ⟨old, oldMember, chosen, rfl⟩
  · exact aliased row old
  · exact assign_aliased (table := table) oldMember (aliased old oldMember) ungenerated accepted chosen

/-- An update changes only the rows. Proof sketch: project the shape from the update. -/
theorem updated_shape (context : Resolved.EvalContext) (table : Table)
    (assignments : List (Nat × Resolved.Expr)) (filter : Option Resolved.Expr) :
    (updated context table assignments filter).shape = table.shape := by rfl

end LiteralData
/-- A direct assignment reads the current values of the input row.
Proof sketch: specialize the assignment evaluator to the stored values. -/
theorem LiteralData.assign_eq (context : Resolved.EvalContext) (columns : List CatalogColumn)
    (assignments : List (Nat × Resolved.Expr)) (row : Row) :
    LiteralData.assign context columns assignments row =
      LiteralData.assignFrom context columns assignments row.values row := by rfl

end Belay.Sqlite.Model
