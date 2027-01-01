module

public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Write.Assignments
public import BelaySqliteDomain.Resolution.Write.ForeignKeyPlan
public import BelaySqliteDomain.Resolution.Write.RowWrites
import BelaySqliteDomain.Catalog.AddColumnReadLaws
import BelaySqliteDomain.Catalog.CatalogLookupLaws
import BelaySqliteDomain.Forms.FormLaws
import BelaySqliteDomain.Resolution.Scope.TracedLaws
import BelaySqliteDomain.Resolution.TracedAttr
import BelaySqliteDomain.Resolution.Write.ResolutionLaws
import BelaySqliteDomain.Values.Core.ValueLaws
import all BelaySqliteDomain.Resolution.Scope.Bindings
import all BelaySqliteDomain.Resolution.Scope.Context
import all BelaySqliteDomain.Resolution.Write.Assignments
import all BelaySqliteDomain.Resolution.Write.ForeignKeyPlan
import all BelaySqliteDomain.Resolution.Write.RowWrites

public section

set_option doc.verso true

/-! Assignments that read a row preserve the bounds on its column positions. -/

namespace Belay.Sqlite.Model

/-- For every one-table scope and written identifier that names a column of the table, the identifier
mentions a column of the scope ({name}`mentionsColumn`). In plain words, a written value that uses a
column of the table depends on the row. The result is the same whether the table has an alias or a
catalog position. Proof sketch: the scope has the table as its one visible source, and the column is
found in it, so the matching positions are not empty. -/
theorem mentionsColumn_identifier_singleAt {position : Option Nat} {tableName name : Identifier}
    {columns : List CatalogColumn} {rowid aliased : Bool} {index : Nat} (quote : Syntax.QuoteKind)
    (found : columnPosition columns name = some index) :
    mentionsColumn (Scope.singleAt position tableName columns rowid aliased) (.identifier name quote) = true := by
  simp [mentionsColumn, Scope.matches, Scope.singleAt, found]

/-- For every scope, position, written expression that mentions a column of the scope, and resolved
expression: the resolved value of the assignment ({name}`assignedExpression`) is the resolved expression
itself. In plain words, a backfill from an expression of the row's cells assigns that expression, not a
constant. Proof sketch: the definition takes the first branch when the expression mentions a column. -/
theorem assignedExpression_of_mentions {scope : Scope} {position : Nat} {expression : Syntax.Expr}
    {resolved : Resolved.Expr} (mentions : mentionsColumn scope expression = true) :
    assignedExpression scope position expression resolved = resolved := by
  simp [assignedExpression, mentions]

/-- For every scope, position, expression and resolved expression, if the resolved expression reads only
columns below a width, so does the resolved value of an assignment ({name}`assignedExpression`): it is
that expression, or the literal of its stored value. Proof sketch: a literal reads no column. -/
theorem assignedExpression_readsBelow {scope : Scope} {position : Nat} {expression : Syntax.Expr}
    {resolved : Resolved.Expr} {width : Nat} (below : resolved.readsBelow width = true) :
    (assignedExpression scope position expression resolved).readsBelow width = true := by
  unfold assignedExpression
  split
  · exact below
  · exact Resolved.Expr.readsBelow_literal _ _

/-! Coverage of explicit assignments by the UPDATE plan. -/

/-- For every shape and assigned list, each assigned position remains in the generated
column dependency closure. Proof sketch: both folds only retain or append positions. -/
theorem CatalogTable.assigned_mem_changedColumns (shape : CatalogTable) (assigned : List Nat) :
    ∀ position ∈ assigned, position ∈ shape.changedColumns assigned := by
  unfold CatalogTable.changedColumns
  apply List.foldlRecOn (motive := fun changed => ∀ position ∈ assigned, position ∈ changed)
  · intro position member
    exact member
  · intro changed before _ _
    apply List.foldlRecOn (motive := fun changed => ∀ position ∈ assigned, position ∈ changed) _ _ before
    intro reached before item _
    repeat' (first | split | dsimp only)
    all_goals first
      | exact before
      | (intro position member; exact List.mem_append_left _ (before position member))

/-! The self-reference and level tests used to select foreign keys for UPDATE. -/

/-- For every table object and catalog-selected link located at that object, its
declaration references the object name. Proof sketch: the selected table lookup gives
folded-name equality. The link need not itself be a child of that table. -/
theorem Catalog.parentLink_selfReferences {catalog : Catalog} {link : ForeignKeyLink} {position : Nat}
    {name : Identifier} {table : CatalogTable} {key : ParentKey}
    (atTarget : catalog[position]? = some { name, entry := .table table })
    (choice : link.parent = catalog.parentLink link.key) (located : link.parent = .located position key) :
    link.key.selfReferences name = true := by
  rw [choice] at located
  obtain ⟨parent, found, _⟩ := Catalog.parentLink_located located
  obtain ⟨object, atObject, _, sameName⟩ := Catalog.findTable_some catalog link.key.table position parent found
  rw [atTarget, Option.some.injEq] at atObject
  subst object
  simpa only [ForeignKey.selfReferences, Identifier.sameName_eq, beq_iff_eq] using sameName.symm

/-- For every link list and UPDATE classified at level zero, all child-change checks
and all parent-change checks are false. Proof sketch: the level-zero branch requires
both filtered lists to be empty. -/
theorem updateLevel_zero_checks {links : List ForeignKeyLink} {position : Nat} {name : Identifier}
    {table : CatalogTable} {changed : List Nat} (zero : updateLevel links position name table changed = 0) :
    (∀ link ∈ childLinks links position, link.key.childChanged changed = false) ∧
    (∀ link ∈ parentLinks links position, link.key.parentChanged table changed = false) := by
  unfold updateLevel at zero
  extract_lets children parents at zero
  split at zero
  · cases zero
  · split at zero
    · rename_i empty
      have childEmpty : children = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).1
      have parentEmpty : parents = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).2
      constructor
      · simpa only [children, List.filter_eq_nil_iff, Bool.not_eq_true] using childEmpty
      · simpa only [parents, List.filter_eq_nil_iff, Bool.not_eq_true] using parentEmpty
    · cases zero

/-! The row width rule of INSERT, and the theorem that resolution meets it. -/

/-- The row width rule ({lit}`lang_insert.html`, R-12183-43719 and R-18927-01951):
for the table columns, the table positions of the written columns, a written row of cells
and a full row of cells:
* The full row has one cell for each table column.
* For each table column, when its position occurs in the written positions, the
  first occurrence {lit}`k` decides: the column has the {lit}`k`-th written cell, or a NULL
  value when the written row has no {lit}`k`-th cell, stored with the column's affinity
  ({name}`Resolved.Cell.stored`; an expression cell is stored
  when the execution evaluates it).
* Every other table column whose default is a time keyword has that keyword as an
  expression cell. An omitted expression default keeps its resolved expression.
  Every remaining omitted column has the value of its default, as
  {name}`defaultValue` gives it, stored with the column's affinity.
Written positions outside the table impose nothing. -/
def RowWidth (columns : List CatalogColumn) (positions : List Nat)
    (written full : List Resolved.Cell) : Prop :=
  full.length = columns.length ∧ ∀ index (h : index < columns.length),
    (∀ k, positions.idxOf? index = some k →
      full[index]? = some ((written[k]?.getD (.value .null)).stored columns[index].affinity)) ∧
    (positions.idxOf? index = none →
      match columns[index].defaultValue.map ColumnDefault.form with
      | some (.clock keyword) => full[index]? = some (.expression (.now keyword))
      | some (.expression term) => full[index]? = some (.expression term)
      | some (.literal ..) | some (.negatedBoolean _) | none =>
        (defaultValue columns[index]).map (fun value => .value (Value.store columns[index].affinity value)) =
          .ok (full[index]?.getD (.value .null)))

/-- For all inputs, a successful {name}`fullCells` gives cells that satisfy
{name}`RowWidth` for the written cells. Proof sketch: {name}`resolveAllFrom_ok` gives the
length and the cell of each column, which is the stored written cell, the expression of
an omitted expression default, or the stored default. -/
theorem fullCells_rowWidth (columns : List CatalogColumn) (positions : List Nat)
    (written cells : List Resolved.Cell) (ok : fullCells columns positions written = .ok cells) :
    RowWidth columns positions written cells := by
  unfold fullCells resolveAll at ok
  obtain ⟨length, each⟩ := resolveAllFrom_ok _ 0 columns cells ok
  refine ⟨by simpa using length, fun index h => ?_⟩
  obtain ⟨cell, hcell, step⟩ := each index columns[index] (List.getElem?_eq_getElem h)
  simp only [Nat.zero_add] at step
  constructor
  · intro k hk
    rw [hk] at step
    simp only at step
    cases step
    exact hcell
  · intro hk
    rw [hk] at step
    simp only at step
    unfold omittedCell at step
    split at step <;> rename_i found <;> rw [found]
    all_goals first
      | cases step; exact hcell
      | cases hdefault : defaultValue columns[index] with
        | error cause => rw [hdefault] at step; cases step
        | ok default =>
          rw [hdefault] at step
          cases step
          simp [hcell, Except.map]

/-- Whenever INSERT resolves to an insert statement:
* The output catalog equals the input catalog.
* {name}`Catalog.findTable` finds the named table at the position in the statement.
* For each output row, some list of positions and some list of cells satisfy
  {name}`RowWidth` for the table's columns and that row. The theorem leaves the
  connection between these lists and the INSERT input unspecified.

Proof sketch: in the insert branch, {name}`resolveAllFrom_ok` identifies each
output row as a result of {name}`fullCells`. Apply {name}`fullCells_rowWidth` to that row. -/
theorem resolveInsert_rowWidth (context : ResolveContext) (catalog after : Catalog)
    (tableName : Identifier) (names : Option (List Identifier)) (rows : List (List Syntax.Expr))
    (conflicts : List Syntax.ConflictClause) (algorithm : Option ConflictAlgorithm)
    (returning : List Syntax.ResultColumn) (subqueries resolvedSubqueries : List Resolved.Query)
    (shapes : SubqueryShapes) (position : Nat) (full : List (List Resolved.Cell))
    (columns : List (Resolved.Expr × String))
    (ok : resolveInsert context catalog tableName names rows conflicts algorithm returning subqueries shapes =
      .ok (.insert position full columns resolvedSubqueries, after)) :
    after = catalog ∧ ∃ table, catalog.findTable tableName = some (position, table) ∧
      ∀ row ∈ full, ∃ positions written, RowWidth table.columns positions written row := by
  unfold resolveInsert resolveInsertTraced at ok
  simp only [traced_drop, prepareError, restrict, issueResolution] at ok
  repeat' split at ok
  all_goals (try (first | (simp at ok; done) | (cases ok; done)))
  cases ok
  obtain ⟨table, found, positions, written, rows_ok⟩ : ∃ table, catalog.findTable tableName = some (position, table) ∧
      ∃ positions written, resolveAll (fun _ row => fullCells table.columns positions row) written = Except.ok full :=
    ⟨_, ‹_›, _, _, ‹_›⟩
  refine ⟨rfl, table, found, fun row member => ?_⟩
  unfold resolveAll at rows_ok
  obtain ⟨length, each⟩ := resolveAllFrom_ok _ 0 written _ rows_ok
  obtain ⟨r, hr⟩ := List.getElem?_of_mem member
  have hlen : r < written.length := by
    have := (List.getElem?_eq_some_iff.mp hr).1; omega
  obtain ⟨value, hvalue, step⟩ := each r written[r] (List.getElem?_eq_getElem hlen)
  rw [hr] at hvalue
  cases hvalue
  exact ⟨positions, written[r], fullCells_rowWidth _ _ _ _ step⟩

/-- For every successful insertion lookup the last visit records the same
destination positions in the target scope, including an omitted column list.
Proof sketch: both lookup branches use the same successful visit rule. -/
theorem insertPositionsTraced_last (table : Identifier) (columns : List CatalogColumn) (scope : Scope)
    (names : Option (List Identifier)) (positions : List Nat)
    (ok : (insertPositionsTraced table columns scope names).drop = .ok positions) :
    (insertPositionsTraced table columns scope names).log.toList.getLast? =
      some ⟨[], .insertion scope table names positions⟩ := by
  unfold insertPositionsTraced at ok ⊢
  exact Traced.last_retain _ _ _ ok

end Belay.Sqlite.Model
