module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
public import Belay.Sqlite.Model.Resolution.Exec
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedRowLaws
import Belay.Sqlite.Model.Resolution.Write.AssignmentLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation

public section

set_option doc.verso true

/-! The cells left unchanged by assignments and foreign key actions. -/

namespace Belay.Sqlite.Model

/-- For every wide row and assignments covered by the changed list, an unmarked or
absent cell keeps its value when its column is not generated. Generated columns elsewhere
are unrestricted. Proof sketch: an existing cell is unassigned; absent cells stay outside
the preserved width. The generated-cell counterexample explains the column premise. -/
theorem LiteralData.assignFrom_coverage (context : Resolved.EvalContext) (shape : CatalogTable)
    (assignments : List (Nat × Resolved.Expr)) (cells : List Value) (old : Row)
    (wide : old.values.length = shape.columns.length)
    (changed : List Nat) (covered : ∀ pair ∈ assignments, pair.1 ∈ changed)
    (position : Nat) (plain : ∀ column, shape.columns[position]? = some column → column.generated = none)
    (outside : position ∉ changed ∨ shape.columns[position]? = none) :
    old.values.getD position .null = (assignFrom context shape.columns assignments cells old).values.getD position .null := by
  cases columnAt : shape.columns[position]? with
  | none =>
    have beyond : shape.columns.length ≤ position := List.getElem?_eq_none_iff.mp columnAt
    have sameLength := assignFrom_length context shape.columns assignments cells old
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | some column =>
    have notChanged : position ∉ changed := by
      rcases outside with untouched | absent
      · exact untouched
      · rw [columnAt] at absent; cases absent
    have notAssigned : ∀ pair ∈ assignments, pair.1 ≠ position := by
      intro pair member equal
      apply notChanged
      exact equal ▸ covered pair member
    have same := assignFrom_unassigned context shape.columns assignments cells old columnAt
      (plain column columnAt) notAssigned
    simp only [List.getD_eq_getElem?_getD, same]

/-- For every shape, literal assignments and row, the action update equals ordinary
literal assignment followed by alias movement. Proof sketch: both folds store the same
values and recompute generated cells, so actions can reuse the assignment laws. -/
theorem setCells_eq_assignFrom (shape : CatalogTable) (cells : List (Nat × Value)) (row : Row) :
    setCells shape cells row = LiteralData.movedRowid shape.rowidAlias
      (LiteralData.assignFrom (.plain 0) shape.columns (cells.map fun (position, value) => (position, Resolved.Expr.literal value))
        [] row) := by
  simp only [setCells, LiteralData.assignFrom, List.foldl_map, Resolved.Expr.eval_literal]

/-- For every wide row and resolved assignments, an unmarked or absent cell keeps its
value after assignment and alias movement if that column is not generated. Proof sketch:
assigned positions remain in {name}`CatalogTable.changedColumns`, and alias movement
keeps values. This is the change function constructed by {lit}`updateKeys`. -/
theorem LiteralData.assign_coverage (context : Resolved.EvalContext) (shape : CatalogTable)
    (assignments : List (Nat × Resolved.Expr)) (old : Row)
    (wide : old.values.length = shape.columns.length)
    (position : Nat) (plain : ∀ column, shape.columns[position]? = some column → column.generated = none)
    (outside : position ∉ shape.changedColumns (assignments.map Prod.fst) ∨ shape.columns[position]? = none) :
    old.values.getD position .null = (movedRowid shape.rowidAlias
      (assign context shape.columns assignments old)).values.getD position .null := by
  rw [movedRowid_values]
  exact assignFrom_coverage context shape assignments old.values old wide _
    (fun pair member => shape.assigned_mem_changedColumns _ _ (List.mem_map.mpr ⟨pair, member, rfl⟩))
    position plain outside

/-- For every wide row and literal action cells covered by the changed list, an unmarked
or absent cell keeps its value if that column is not generated. Proof sketch: rewrite
the action as literal assignment with {name}`setCells_eq_assignFrom`. -/
theorem setCells_coverage (shape : CatalogTable) (cells : List (Nat × Value)) (old : Row)
    (wide : old.values.length = shape.columns.length) (changed : List Nat)
    (covered : ∀ pair ∈ cells, pair.1 ∈ changed)
    (position : Nat) (plain : ∀ column, shape.columns[position]? = some column → column.generated = none)
    (outside : position ∉ changed ∨ shape.columns[position]? = none) :
    old.values.getD position .null = (setCells shape cells old).values.getD position .null := by
  rw [setCells_eq_assignFrom, LiteralData.movedRowid_values]
  apply LiteralData.assignFrom_coverage _ _ _ _ _ wide changed ?_ position plain outside
  intro pair member
  obtain ⟨source, inside, same⟩ := List.mem_map.mp member
  subst pair
  exact covered source inside

/-- For every old aliased row and new row with the same rowid and alias-cell value,
alias movement preserves the old rowid. Without an alias only rowid equality is required.
Proof sketch: an alias cell is the old integer rowid; otherwise movement does nothing. -/
theorem LiteralData.movedRowid_rowid_of_aliased {alias : Option Nat} {old new : Row}
    (aliased : old.Aliased alias) (sameId : new.rowid = old.rowid)
    (sameCell : ∀ position, alias = some position →
      old.values.getD position .null = new.values.getD position .null) :
    (movedRowid alias new).rowid = old.rowid := by
  cases found : alias with
  | none => simpa [movedRowid, found] using sameId
  | some position =>
    have oldCell := (Row.Aliased_iff _ _).mp aliased position found
    have same := sameCell position found
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, oldCell] at same
    cases newCell : new.values[position]? with
    | none => simp [newCell] at same
    | some value =>
      simp only [newCell, Option.getD_some] at same
      subst value
      simp [movedRowid, newCell]

/-- For every wide aliased row and resolved assignments, the changed list omitting the
alias preserves the rowid if its column is not generated. Proof sketch: assignment keeps
the alias cell, and {name}`LiteralData.movedRowid_rowid_of_aliased` keeps the rowid. -/
theorem LiteralData.assign_rowid_of_unmoved (context : Resolved.EvalContext) (shape : CatalogTable)
    (assignments : List (Nat × Resolved.Expr)) (old : Row)
    (wide : old.values.length = shape.columns.length)
    (aliased : old.Aliased shape.rowidAlias)
    (plain : ∀ position, shape.rowidAlias = some position →
      ∀ column, shape.columns[position]? = some column → column.generated = none)
    (unmoved : shape.rowidAlias.any (shape.changedColumns (assignments.map Prod.fst)).contains = false) :
    (movedRowid shape.rowidAlias (assign context shape.columns assignments old)).rowid = old.rowid := by
  apply movedRowid_rowid_of_aliased (new := assign context shape.columns assignments old) aliased rfl
  intro position alias
  apply assignFrom_coverage context shape assignments old.values old wide _
    (fun pair member => shape.assigned_mem_changedColumns _ _ (List.mem_map.mpr ⟨pair, member, rfl⟩))
    position (plain position alias)
  left
  simpa [alias] using unmoved

/-! Mapped foreign-key actions use exactly their reported assigned targets. -/

/-- A successful optional value map retains the original list of target positions.
Proof sketch: induct on the positions. A successful map pairs the first position with its
value and leaves a successful map of the remaining positions. -/
private theorem mapM_pairs (source : List Nat) (get : Nat → Option Value)
    {cells : List (Nat × Value)} (found : source.mapM (fun position => (get position).map (position, ·)) = some cells) :
    cells.map Prod.fst = source := by
  induction source generalizing cells with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at found
    subst cells
    rfl
  | cons head tail ih =>
    simp only [List.mapM_cons, bind, Option.bind] at found
    cases valueAt : get head with
    | none => simp [valueAt] at found
    | some value =>
      cases tailAt : tail.mapM (fun position => (get position).map (position, ·)) with
      | none => simp [valueAt, tailAt] at found
      | some rest =>
        simp only [valueAt, tailAt, Option.map_some, pure, Option.some.injEq] at found
        subst cells
        simp only [List.map_cons, ih tailAt]

/-- For every successful CASCADE, SET NULL or SET DEFAULT cell list, its targets equal
the selected child projection in order, including repeated columns. NO ACTION and RESTRICT
are outside this law. Proof sketch: the three constructors map that projection directly. -/
theorem actionCells_positions {child parent : CatalogTable} {link : ForeignKeyLink} {key : ParentKey}
    {new : Row} {action : Syntax.ForeignKeyAction} {cells : List (Nat × Value)}
    (active : action = .cascade ∨ action = .setNull ∨ action = .setDefault)
    (found : actionCells child parent link key new action = some cells) :
    cells.map Prod.fst = childPositions link key := by
  rcases active with same | same | same <;> subst action
  · simp only [actionCells, Option.some.injEq] at found
    subst cells
    simp only [List.map_map, Function.comp_def, List.zipIdx_map_fst]
  · simp only [actionCells, Option.some.injEq] at found
    subst cells
    simp only [List.map_map, Function.comp_def, List.map_id']
  · exact mapM_pairs _ _ found

/-- For every successful writing action and wide child row, an unmarked or absent cell
keeps its value if its column is not generated. The changed list is the closure of the
selected child projection. Proof sketch: {name}`actionCells_positions` supplies assignment
coverage to {name}`setCells_coverage`. -/
theorem actionCells_coverage {child parent : CatalogTable} {link : ForeignKeyLink} {key : ParentKey}
    {new old : Row} {action : Syntax.ForeignKeyAction} {cells : List (Nat × Value)}
    (active : action = .cascade ∨ action = .setNull ∨ action = .setDefault)
    (found : actionCells child parent link key new action = some cells)
    (wide : old.values.length = child.columns.length)
    (position : Nat) (plain : ∀ column, child.columns[position]? = some column → column.generated = none)
    (outside : position ∉ child.changedColumns (childPositions link key) ∨ child.columns[position]? = none) :
    old.values.getD position .null = (setCells child cells old).values.getD position .null := by
  apply setCells_coverage child cells old wide _ ?_ position plain outside
  intro pair member
  apply child.assigned_mem_changedColumns
  rw [← actionCells_positions active found]
  exact List.mem_map.mpr ⟨pair, member, rfl⟩

/-! The cells and rowids preserved by a row change and by literal foreign key actions. -/

/-- For every wide aliased row and literal cells covered by a changed list that omits
the alias, the action keeps its rowid if the alias column is not generated. Proof sketch:
rewrite to assignment, preserve the alias cell, and then preserve the rowid. -/
theorem setCells_rowid_of_unmoved (shape : CatalogTable) (cells : List (Nat × Value)) (old : Row)
    (wide : old.values.length = shape.columns.length) (changed : List Nat)
    (covered : ∀ pair ∈ cells, pair.1 ∈ changed)
    (aliased : old.Aliased shape.rowidAlias)
    (plain : ∀ position, shape.rowidAlias = some position →
      ∀ column, shape.columns[position]? = some column → column.generated = none)
    (unmoved : shape.rowidAlias.any changed.contains = false) :
    (setCells shape cells old).rowid = old.rowid := by
  rw [setCells_eq_assignFrom]
  apply LiteralData.movedRowid_rowid_of_aliased (new := LiteralData.assignFrom (.plain 0)
    shape.columns (cells.map fun (position, value) => (position, Resolved.Expr.literal value)) [] old) aliased rfl
  intro position alias
  apply LiteralData.assignFrom_coverage _ _ _ _ _ wide changed ?_ position (plain position alias) ?_
  · intro pair member
    obtain ⟨source, inside, same⟩ := List.mem_map.mp member
    subst pair
    exact covered source inside
  · left
    simpa [alias] using unmoved

/-- For every wide, correctly aliased old row, a change keeps each unmarked or absent
column and keeps the rowid when its alias is unmarked. The changed list can overapproximate
effects. Use this primitive for custom changes; assignment helpers discharge it structurally. -/
structure RowChange.Covers (shape : CatalogTable) (changed : List Nat) (change : Row → Row) : Prop where
  /-- Every wide, aliased old row keeps cells outside the changed list or table columns. -/
  cells : ∀ old, old.values.length = shape.columns.length → old.Aliased shape.rowidAlias →
    ∀ position, position ∉ changed ∨ shape.columns[position]? = none →
      old.values.getD position .null = (change old).values.getD position .null
  /-- Every wide, aliased old row keeps its rowid when the alias is outside the changed list. -/
  rowid : ∀ old, old.values.length = shape.columns.length → old.Aliased shape.rowidAlias →
    shape.rowidAlias.any changed.contains = false → (change old).rowid = old.rowid

/-- For any assignments covered by the changed list, if each unmarked column is
nongenerated, the actual assignment and alias update cover all effects on every wide,
aliased input row. Marked generated columns need no such restriction.
Proof sketch: apply assignment coverage to each untouched cell and the unmoved alias. -/
theorem RowChange.Covers.assignFrom (context : Resolved.EvalContext) (shape : CatalogTable)
    (assignments : List (Nat × Resolved.Expr)) (cells : Row → List Value) (changed : List Nat)
    (covered : ∀ pair ∈ assignments, pair.1 ∈ changed)
    (plain : ∀ position ∉ changed, ∀ column, shape.columns[position]? = some column → column.generated = none) :
    Covers shape changed (fun old => LiteralData.movedRowid shape.rowidAlias
      (LiteralData.assignFrom context shape.columns assignments (cells old) old)) where
  cells old wide _ position outside := by
    rw [LiteralData.movedRowid_values]
    apply LiteralData.assignFrom_coverage context shape assignments (cells old) old wide changed covered position ?_ outside
    intro column atColumn
    rcases outside with untouched | absent
    · exact plain position untouched column atColumn
    · rw [atColumn] at absent; cases absent
  rowid old wide aliased unmoved := by
    apply LiteralData.movedRowid_rowid_of_aliased
      (new := LiteralData.assignFrom context shape.columns assignments (cells old) old) aliased rfl
    intro position alias
    have outside : position ∉ changed := by simpa [alias] using unmoved
    exact LiteralData.assignFrom_coverage context shape assignments (cells old) old wide changed covered
      position (plain position outside) (.inl outside)

/-- For literal assignments covered by the changed list and nongenerated unmarked
columns, the actual action change covers all effects on wide, aliased inputs.
Proof sketch: rewrite literal cell updates as assignments and use their coverage theorem. -/
theorem RowChange.Covers.of_setCells (shape : CatalogTable) (cells : List (Nat × Value)) (changed : List Nat)
    (covered : ∀ pair ∈ cells, pair.1 ∈ changed)
    (plain : ∀ position ∉ changed, ∀ column, shape.columns[position]? = some column → column.generated = none) :
    Covers shape changed (setCells shape cells) := by
  have same : setCells shape cells = fun old => LiteralData.movedRowid shape.rowidAlias
      (LiteralData.assignFrom (.plain 0) shape.columns
        (cells.map fun (position, value) => (position, Resolved.Expr.literal value)) [] old) := by
    funext old
    exact setCells_eq_assignFrom shape cells old
  rw [same]
  apply Covers.assignFrom _ _ _ (fun _ => []) _ ?_ plain
  intro pair member
  obtain ⟨source, inside, equal⟩ := List.mem_map.mp member
  subst pair
  exact covered source inside

end Belay.Sqlite.Model
