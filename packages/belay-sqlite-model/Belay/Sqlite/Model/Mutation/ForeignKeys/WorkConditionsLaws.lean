module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.RowCoverageLaws
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRun
public import Belay.Sqlite.Model.Mutation.Writes.RowEngine
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import Belay.Sqlite.Model.Resolution.Write.AssignmentLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRun

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Input-independent conditions for an UPDATE change: all reported effects cover the
actual cells and rowid, and low-level stale parent scans cannot scan the target as a child.
These are effect/mapping facts, not assumptions about the final database's validity. -/
structure ForeignKeyUpdateConditions (catalog : Catalog) (position : Nat) (change : Row → Row) (changed : List Nat) : Prop where
  /-- Every actual target shape has complete cell and rowid coverage for this change. -/
  cells : ∀ shape, catalog.tableAt position = some shape → RowChange.Covers shape changed change
  /-- When a stale row can be scanned, no processed parent link has the updated table as its child. -/
  scans : ∀ name shape, catalog[position]? = some {name, entry := .table shape} →
    (updateLevel catalog.foreignKeyLinks position name shape changed ≤ 1 ∧
      (shape.rowidAlias.any changed.contains || (shape.withoutRowid && shape.primaryKey.any changed.contains)) = false) →
    ∀ link ∈ (parentLinks catalog.foreignKeyLinks position).filter (·.key.parentChanged shape changed), link.child ≠ position

/-- Raw UPDATE work has the explicit cell and stale-scan conditions; INSERT and DELETE
work require nothing here. This permits custom raw changes through a proved effect contract. -/
def RowWork.ForeignKeySafe (catalog : Catalog) : RowWork → Prop
  | .update position change _ changed _ _ => ForeignKeyUpdateConditions catalog position change changed
  | .insert .. | .delete .. => True

/-- Each trigger UPDATE's actual assignment constructor satisfies the UPDATE conditions
for every target shape, evaluation context and trigger-cell list. Other trigger steps
require nothing here. This covers generated work before any nested input is chosen. -/
def Resolved.Step.ForeignKeySafe (catalog : Catalog) : Resolved.Step → Prop
  | .update position assignments _ _ _ => ∀ shape, catalog.tableAt position = some shape →
      ∀ context cells, ForeignKeyUpdateConditions catalog position
        (fun row => LiteralData.movedRowid shape.rowidAlias
          (LiteralData.assignFrom context shape.columns assignments (row.values ++ cells) row))
        (shape.changedColumns (assignments.map Prod.fst))
  | .insert .. | .delete .. | .query .. | .raise .. => True

/-- Every step of every supplied trigger program has its generated-work conditions.
Empty program lists and empty bodies impose no conditions. -/
def ProgramsForeignKeySafe (catalog : Catalog) (programs : List Resolved.Program) : Prop :=
  ∀ program ∈ programs, ∀ step ∈ program.body, step.ForeignKeySafe catalog

/-- For every catalog link and selected writing action, each actual successful cell
construction satisfies the UPDATE conditions at the child. Both action forms and every
parent lookup position, new row and returned cell list are covered. NO ACTION, RESTRICT
and failed cell constructions impose nothing; cascaded DELETE needs no UPDATE condition. -/
def ActionsForeignKeySafe (catalog : Catalog) : Prop :=
  ∀ link ∈ catalog.foreignKeyLinks, ∀ action,
    (action = link.key.onDelete ∨ action = link.key.onUpdate) →
    (action = .cascade ∨ action = .setNull ∨ action = .setDefault) →
    ∀ position parentPosition key parent child new cells,
    link.parent = .located parentPosition key → catalog.tableAt position = some parent →
    catalog.tableAt link.child = some child → actionCells child parent link key new action = some cells →
    ForeignKeyUpdateConditions catalog link.child (setCells child cells) (child.changedColumns (childPositions link key))

/-- For every frame with the supplied programs, permitted raw work and good input,
the nested runner preserves the foreign-key success/stop contract. Other frames or unsafe
work impose nothing. This is the induction hypothesis for the actual row engine. -/
def NestedRun.ForeignKeyKeeps (profile : Profile) (catalog : Catalog) (programs : List Resolved.Program)
    (nested : NestedRun) : Prop :=
  ∀ frame work state, frame.programs = programs → work.ForeignKeySafe catalog → KeyState.ForeignKeyInvariant profile catalog state →
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) (nested frame work state)

/-- For every matching frame and admitted input, a successful BEFORE UPDATE program
sequence that continues the row keeps the target table's rows. Ended or failed sequences
impose nothing here. Other tables can change. This target frame ensures that UPDATE's
captured old row remains available without assuming the final row-reference atom. -/
def NestedRun.BeforeUpdateFrame (profile : Profile) (catalog : Catalog) (programs : List Resolved.Program)
    (nested : NestedRun) : Prop :=
  ∀ frame position assigned cells state reached ended, frame.programs = programs →
    (state.database catalog).Admitted profile →
    runPrograms catalog nested frame position .before (.update (some assigned)) cells state = .ok (reached, ended) →
    ended = false → (reached.database catalog).rowsAt position = (state.database catalog).rowsAt position

/-- For an actual target shape, suppose each unmarked column is nongenerated and has
affinity other than NUMERIC. Marked columns impose no restriction. If all parent links
have another child table, the resolved assignment satisfies {name}`ForeignKeyUpdateConditions`
for every context and input-cell function. Proof sketch: {name}`RowChange.Covers.assignFrom`
preserves unmarked cells and an unmarked alias. Every scanned parent is separate. -/
theorem ForeignKeyUpdateConditions.assignFrom {catalog : Catalog} {position : Nat}
    (shape : CatalogTable) (found : catalog.tableAt position = some shape)
    (context : Resolved.EvalContext) (assignments : List (Nat × Resolved.Expr)) (cells : Row → List Value)
    (plain : ∀ cell ∉ shape.changedColumns (assignments.map Prod.fst), ∀ column,
      shape.columns[cell]? = some column → column.generated = none ∧ column.affinity ≠ .numeric)
    (apart : ∀ link ∈ parentLinks catalog.foreignKeyLinks position, link.child ≠ position) :
    ForeignKeyUpdateConditions catalog position
      (fun row => LiteralData.movedRowid shape.rowidAlias
        (LiteralData.assignFrom context shape.columns assignments (cells row) row))
      (shape.changedColumns (assignments.map Prod.fst)) where
  cells other atOther := by
    have same : other = shape := Option.some.inj (atOther.symm.trans found)
    subst other
    exact RowChange.Covers.assignFrom context shape assignments cells _
      (fun pair member => shape.assigned_mem_changedColumns _ _ (List.mem_map.mpr ⟨pair, member, rfl⟩)) plain
  scans _ _ _ _ link member := apart link (List.mem_filter.mp member).1

/-- A nested run preserves the foreign-key invariant when the frame uses the stated
programs and the work is safe. Proof sketch: specialize the preservation hypothesis. -/
theorem NestedRun.ForeignKeyKeeps.apply {profile : Profile} {catalog : Catalog}
    {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : NestedRun.ForeignKeyKeeps profile catalog programs nested) (frame : RowFrame)
    (work : RowWork) (state : KeyState) (same : frame.programs = programs)
    (safe : work.ForeignKeySafe catalog) (holds : KeyState.ForeignKeyInvariant profile catalog state) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (nested frame work state) := keeps frame work state same safe holds

/-- A deletion supplies no column assignments to check.
Proof sketch: reduce the DELETE branch of work safety. -/
theorem RowWork.foreignKeySafe_delete (catalog : Catalog) (target : Nat) (ids : List Int)
    (record ignore fire : Bool) : RowWork.ForeignKeySafe catalog (.delete target ids record ignore fire) := by
  trivial

/-- The extra foreign-key work conditions concern only UPDATE.
Proof sketch: split on the work constructor. -/
theorem RowWork.foreignKeySafe_iff (work : RowWork) (catalog : Catalog) :
    work.ForeignKeySafe catalog ↔ match work with
    | .update position change _ changed _ _ => ForeignKeyUpdateConditions catalog position change changed
    | .insert .. | .delete .. => True := by
  cases work <;> rfl

/-- Conditions on row-engine rules for selected row-reference preservation: enforcement
is on, schema comparisons hold for future stored values, generated programs and actions
satisfy their effect conditions, and every credited fuel level has the BEFORE target frame.
These conditions describe inputs and intermediate effects, not the final row atom. -/
structure Resolved.WriteRules.ForeignKeyConditions (profile : Profile) (catalog : Catalog)
    (rules : Resolved.WriteRules) : Prop where
  /-- The actual row engine checks catalog-selected foreign keys. -/
  enforced : rules.keys = true
  /-- Every selected comparison is consistent for future stored rows and checked parent keys. -/
  comparisons : catalog.ForeignKeyComparisons
  /-- Every generated trigger step satisfies its explicit UPDATE effect conditions. -/
  programs : ProgramsForeignKeySafe catalog rules.programs
  /-- Every generated writing FK action satisfies its explicit UPDATE effect conditions. -/
  actions : ActionsForeignKeySafe catalog
  /-- At every fuel, a continuing BEFORE UPDATE sequence retains the target rows. -/
  before : ∀ fuel, (NestedRun.credited (runRows catalog catalog.foreignKeyLinks fuel)).BeforeUpdateFrame profile catalog rules.programs

/-- Structural conditions for ordinary resolved UPDATE assignments. Unmarked columns
are nongenerated and have affinity other than NUMERIC. Any processed low-level stale
parent scan has another child table.
The raw row-change contract remains available for changes with other proved coverage facts.
These conditions quantify catalog definitions rather than input or final row validity. -/
structure ForeignKeyAssignmentConditions (catalog : Catalog) (position : Nat)
    (assignments : List (Nat × Resolved.Expr)) : Prop where
  /-- Each unmarked column of every actual target shape is nongenerated and has
  affinity other than NUMERIC. Missing or marked columns impose no condition. -/
  plain : ∀ shape, catalog.tableAt position = some shape → ∀ cell ∉ shape.changedColumns (assignments.map Prod.fst),
    ∀ column, shape.columns[cell]? = some column → column.generated = none ∧ column.affinity ≠ .numeric
  /-- Every processed parent link has a different child when the update retains a stale row. -/
  scans : ∀ name shape, catalog[position]? = some {name, entry := .table shape} →
    (updateLevel catalog.foreignKeyLinks position name shape (shape.changedColumns (assignments.map Prod.fst)) ≤ 1 ∧
      (shape.rowidAlias.any (shape.changedColumns (assignments.map Prod.fst)).contains ||
        (shape.withoutRowid && shape.primaryKey.any (shape.changedColumns (assignments.map Prod.fst)).contains)) = false) →
    ∀ link ∈ (parentLinks catalog.foreignKeyLinks position).filter
      (·.key.parentChanged shape (shape.changedColumns (assignments.map Prod.fst))), link.child ≠ position

/-- For any structural assignment conditions and actual target shape, every evaluation
context and source-cell function generates raw UPDATE work with complete effects and safe
stale scans. Proof sketch: assignment targets remain in the changed closure; assignment
coverage preserves every other cell and unmarked rowid alias, while the scan condition is
read from the same target definition. -/
theorem ForeignKeyAssignmentConditions.work {catalog : Catalog} {position : Nat}
    {assignments : List (Nat × Resolved.Expr)} (conditions : ForeignKeyAssignmentConditions catalog position assignments)
    (shape : CatalogTable) (found : catalog.tableAt position = some shape)
    (context : Resolved.EvalContext) (cells : Row → List Value) :
    ForeignKeyUpdateConditions catalog position
      (fun row => LiteralData.movedRowid shape.rowidAlias
        (LiteralData.assignFrom context shape.columns assignments (cells row) row))
      (shape.changedColumns (assignments.map Prod.fst)) where
  cells other atOther := by
    have same : other = shape := Option.some.inj (atOther.symm.trans found)
    subst other
    exact RowChange.Covers.assignFrom context shape assignments cells _
      (fun pair member => shape.assigned_mem_changedColumns _ _ (List.mem_map.mpr ⟨pair, member, rfl⟩))
      (conditions.plain shape found)
  scans name other atOther := by
    have selected : catalog.tableAt position = some other := by simp only [Catalog.tableAt_eq, atOther]
    have same : other = shape := Option.some.inj (selected.symm.trans found)
    subst other
    exact conditions.scans name shape atOther

/-- For any state transformation that keeps rows, images and the immediate counter, mapping it
over a result preserves the foreign-key success/stop contract. Proof sketch: combine the
database-fact and counter mapping laws, including FAIL and rollback carriers. -/
theorem KeyResult.mapState_foreignKeyInvariant {profile : Profile} {catalog : Catalog} {change : KeyState → KeyState}
    (rows : ∀ state, (change state).rows = state.rows) (images : ∀ state, (change state).images = state.images)
    (counter : ∀ state, (change state).counter = state.counter)
    {result : Except KeyStop KeyState} (good : ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) result) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog) (KeyResult.mapState change result) :=
  by
    cases result with
    | ok state => exact KeyState.foreignKeyInvariant_of_rows_counter (rows state) (images state) (counter state) good
    | error stop =>
      exact ResultHolds.and
        (KeyResult.mapState_holds rows images (good.imp (fun _ pair => pair.1.1) (fun _ pair => pair.1)))
        (KeyResult.mapState_counterBound rows counter (good.imp (fun _ pair => pair.2) (fun _ pair => pair.2)))

/-- If a nested runner preserves the foreign-key invariant for matching safe work, its
credited wrapper does too. Proof sketch: resetting/restoring statement counts keeps rows
and the immediate foreign-key counter on both success and stop branches. -/
theorem NestedRun.credited_foreignKeyKeeps {profile : Profile} {catalog : Catalog}
    {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : nested.ForeignKeyKeeps profile catalog programs) :
    (NestedRun.credited nested).ForeignKeyKeeps profile catalog programs := by
  intro frame work state same safe good
  have ran := keeps frame work { state with own := 0 } same safe good
  unfold NestedRun.credited
  dsimp only
  cases result : nested frame work { state with own := 0 } with
  | error stop =>
    rw [result] at ran
    exact KeyResult.mapState_foreignKeyInvariant (change := fun reached : KeyState =>
      { reached with own := state.own, inserted := state.inserted }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ran
  | ok reached =>
    rw [result] at ran
    exact ran

/-- For a selected action on a catalog link, a matching frame, good input, safe generated
actions and a preserving nested runner, actual action execution has the invariant.
Proof sketch: inspect the actual action; writes use their generated-work condition and
nested contract, while skipped or undescribed branches preserve the result contract. -/
theorem runAction_foreignKeyInvariant {profile : Profile} {catalog : Catalog} {programs : List Resolved.Program} {nested : NestedRun}
    (keeps : nested.ForeignKeyKeeps profile catalog programs) (frame : RowFrame) (same : frame.programs = programs)
    (safe : ActionsForeignKeySafe catalog) (link : ForeignKeyLink) (inside : link ∈ catalog.foreignKeyLinks)
    (action : Syntax.ForeignKeyAction) (selected : action = link.key.onDelete ∨ action = link.key.onUpdate)
    (position : Nat) (old : Row) (new : Option Row) {state : KeyState} (good : KeyState.ForeignKeyInvariant profile catalog state) :
    ResultHolds (KeyState.ForeignKeyInvariant profile catalog) (KeyStop.ForeignKeyInvariant profile catalog)
      (runAction catalog (nested frame.action) link action position old new state) := by
  unfold runAction
  repeat' (first | split | dsimp only)
  all_goals first | exact good | trivial | skip
  all_goals
    refine keeps frame.action _ _ same ?_ good
    · first
      | trivial
      | exact safe link inside _ selected (by simp) position _ _ _ _ _ _
          (by assumption) (by assumption) (by assumption) (by assumption)

end Belay.Sqlite.Model
