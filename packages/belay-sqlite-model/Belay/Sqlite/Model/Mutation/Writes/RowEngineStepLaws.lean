module

public import Belay.Sqlite.Model.Bags.BagLaws
public import Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
public import Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
public import Belay.Sqlite.Model.Mutation.Writes.RowMutation
public import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyRows
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState
import all Belay.Sqlite.Model.Mutation.Triggers.TriggerRunLaws
import all Belay.Sqlite.Model.Mutation.Writes.RowMutation

public section

set_option doc.verso true

/-! The rows retained by DELETE and the predicates whose selected rows survive it
(ADR 0017, S6). -/

namespace Belay.Sqlite.Model

/-- DELETE preserves the order of surviving rows. Proof sketch: the implementation
filters the original rows, so the result is a sublist. -/
theorem LiteralData.deleted_rows_sublist (context : Resolved.EvalContext) (table : Table)
    (filter : Option Resolved.Expr) : (deleted context table filter).rows.Sublist table.rows := by
  unfold deleted
  exact List.filter_sublist


/-- For every table, evaluation context and optional DELETE predicate, scanning the table
produced by {name}`LiteralData.deleted` gives a permutation of the original rows for which
{name}`Resolved.conditionKeeps` is false. A false or NULL predicate keeps that row in the table.
Omitting the predicate deletes every row. Proof sketch: project the row values in
{name}`Table.scan_filterRows` and move the filter through that projection. -/
theorem Resolved.sourceRows_deleted (table : Table) (ctx : Resolved.EvalContext) (p : Option Resolved.Expr) :
    (sourceRows (LiteralData.deleted ctx table p)).Perm
      ((sourceRows table).filter fun row => !(conditionKeeps p ctx row)) := by
  simpa only [sourceRows_eq, List.filter_map, Function.comp_def, conditionKeeps_eq,
    LiteralData.selected, LiteralData.deleted, Table.filterRows_eq] using
    (table.scan_filterRows (fun r => !LiteralData.selected ctx p r)).map Row.values

/-- For every table, keep predicate, context and optional DELETE filter, every value in the
original scan for which the keep predicate is true occurs after the delete exactly when the keep
predicate and the DELETE filter are disjoint on that scan ({name}`RowFilter.DisjointOn`).
With no DELETE filter, this requires the keep predicate to be false for all rows in the scan.
Proof sketch: {name}`Resolved.sourceRows_deleted`
turns membership after the delete into membership in the filtered scan. -/
theorem Resolved.selected_subset_deleted_iff {table : Table} {ctx : Resolved.EvalContext}
    {filter : Option Resolved.Expr} {keep : List Value → Bool} :
    (sourceRows table).filter keep ⊆ sourceRows (LiteralData.deleted ctx table filter) ↔
      RowFilter.DisjointOn (sourceRows table) keep (conditionKeeps filter ctx) := by
  rw [RowFilter.disjointOn_iff_impliesOn_complement, RowFilter.impliesOn_iff_subset]
  exact forall_congr' fun _ => imp_congr_right fun _ => (sourceRows_deleted table ctx filter).mem_iff

/-! The deletion of a row and the foreign-key actions keep the invariant of the row engine for
an atom (ADR 0022, D3, slices 2 and 3): a delete stores a sublist of the rows, and an action is a
nested write. -/

variable {invariant : Database → Prop}

/-- For every invariant, catalog, run of the nested writes, link, action, position, old row, new row and
state: if the run keeps the invariant of the row engine from each state that satisfies
{name}`KeyState.Holds`, and the state satisfies it, the result of {name}`runAction` keeps
the invariant (a success satisfies {name}`KeyState.Holds` and a stop
{name}`KeyStop.Holds`). Proof sketch: each branch keeps the state, fails without a state, or
is the nested run with the changed tables noted. -/
theorem runAction_holds {catalog : Catalog} {run : RowWork → KeyState → Except KeyStop KeyState}
    (keeps : ∀ work state, state.Holds invariant catalog →
      ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog) (run work state))
    (link : ForeignKeyLink) (action : Syntax.ForeignKeyAction) (position : Nat) (old : Row) (new : Option Row)
    {state : KeyState} (holds : state.Holds invariant catalog) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
      (runAction catalog run link action position old new state) := by
  unfold runAction
  repeat' (first | split | dsimp only)
  all_goals first | exact holds | trivial | exact ResultHolds.map (keeps _ _ holds) fun _ reached => reached

/-- For every invariant with {name}`WriteLaws`, catalog, links, nested run, frame, position, flags, state and rowid: if the nested
run keeps the invariant ({name}`NestedRun.Keeps`) and the state satisfies
{name}`KeyState.Holds`, the result of {name}`deleteRow` keeps the invariant. Proof sketch:
the programs before and after the delete keep it ({name}`runPrograms_holds`), the foreign-key
steps keep the rows ({name}`oldSteps_rows`), the delete stores a sublist of the rows
({name}`KeyState.holds_changeRows_sublist`), and each action keeps it
({name}`runAction_holds`). -/
theorem deleteRow_holds (laws : WriteLaws invariant) {catalog : Catalog} {links : List ForeignKeyLink} {nested : NestedRun}
    (keeps : nested.Keeps invariant catalog) (frame : RowFrame) (position : Nat) (record ignore fire : Bool)
    {state : KeyState} (holds : state.Holds invariant catalog) (rowid : Int) :
    ResultHolds (KeyState.Holds invariant catalog) (KeyStop.Holds invariant catalog)
      (deleteRow catalog links nested frame position record ignore fire state rowid) := by
  unfold deleteRow
  split
  · dsimp only
    split <;> refine ResultHolds.bind (good := fun reached : KeyState × Bool => reached.1.Holds invariant catalog) ?_
      fun reached good => ?_
    all_goals first | exact runPrograms_holds keeps _ _ _ _ _ holds | exact holds | skip
    all_goals
      obtain ⟨reachedState, ended⟩ := reached
      dsimp only
      split
      · exact good
      · split
        · refine ResultHolds.bind ((oldSteps_rows _ _ _ _ _ _ _).holds_of_rows good) fun checked same => ?_
          have removed := KeyState.holds_changeRows_sublist laws same (position := position)
            (change := fun rows => rows.filter (·.rowid != rowid)) fun rows => List.filter_sublist
          refine ResultHolds.bind (ResultHolds.foldlM (fun acted link good =>
            runAction_holds (keeps frame.action) link _ position _ none good) _ _ removed) fun acted good => ?_
          first
            | exact good
            | exact ResultHolds.bind (runPrograms_holds keeps _ _ _ _ _ good) fun _ reached => reached
        · exact good
  · exact holds

end Belay.Sqlite.Model
