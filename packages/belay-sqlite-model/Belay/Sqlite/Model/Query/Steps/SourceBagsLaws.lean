module

import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Eval.DatabaseSources
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
import all Belay.Sqlite.Model.Query.Steps.JoinBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.DatabaseSources
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-!
# The source rows of a query block as a bag

This module gives the bag form of the source state ({lit}`SourceBag`) and of the join of one more
source ({lit}`QuerySource.joinBag`). For each list of sources without a derived source, the bag
of the rows that {name}`Query.source` gives is the fold of {lit}`QuerySource.joinBag`
({lit}`Query.source_toBag`). So the order of a table scan and the order of the rows so far do not
change the bag of the source rows, and a certificate has no choice for them.
-/

/-- The source rows of a query as a bag: the bag form of {name}`SourceRows`, with the same width,
fault and outer cells. -/
structure SourceBag where
  /-- The joined rows, without an order. -/
  rows : Bag (List Value)
  /-- The number of cells of a joined row. -/
  width : Nat
  /-- The fault of the source, as {name}`SourceRows.fault`. -/
  fault : Fault
  /-- The enclosing query's cells, as {name}`SourceRows.outer`. -/
  outer : List Value

/-- The bag form of source rows: the bag of the rows, and the other fields unchanged. -/
def SourceRows.toBag (state : SourceRows) : SourceBag :=
  ⟨Bag.ofList state.rows, state.width, state.fault, state.outer⟩

/-- Join the candidate bag of one source of the given width. The join
keeps the incoming fault and uses the enclosing cells when it pads an unmatched right row. -/
def SourceBag.joinCandidates (state : SourceBag) (context : EvalContext) (join : QuerySource)
    (width : Nat) (candidates : Bag (List Value)) : SourceBag :=
  { state with
    rows := joinRowsBag context state.width state.rows join width candidates state.outer,
    width := state.width + width }

/-- For each table: the bag of its rows in scan order ({name}`sourceRows`) is the bag of its
stored rows. The scan order is not a choice of a certificate: a later step reads only the bag.
Proof sketch: the scan order is a stable sort of the stored rows, a permutation of them. -/
theorem ofList_sourceRows (table : Table) :
    Bag.ofList (sourceRows table) = Bag.ofList (table.rows.map Row.values) := by
  apply Bag.ofList_eq_iff.mpr
  unfold sourceRows Table.scanRows
  split <;> exact (Bags.stableSort_perm _ _).map _

/-- The candidate rows of {lit}`json_each` for one row so far: its rows over the values of its
arguments on that row, or no rows when the call fails. -/
def eachCandidates (context : EvalContext) (json : Expr) (path : Option Expr) (row : List Value) :
    List (List Value) :=
  (Json.eachRows (json.eval context row) (path.map (·.eval context row))).toOption.getD []

/-- Whether {lit}`json_each` fails for one row so far. -/
def eachFails (context : EvalContext) (json : Expr) (path : Option Expr) (row : List Value) :
    Bool :=
  match Json.eachRows (json.eval context row) (path.map (·.eval context row)) with
  | .ok _ => false
  | .error _ => true

/-- The bag rows so far joined with one more source: the bag form of {name}`QuerySource.join`. A
table and a table of the initial database give the bag of their stored rows; {lit}`json_each`
gives, for each row so far, {name}`joinRowBag` over its candidates; when the call fails for some
row, the fault is the join of the incoming fault with {lit}`may`, else the incoming fault stays;
a pragma gives the bag of its rows. Each join is
{name}`joinRowsBag`. A derived source gives {lean}`(none : Option SourceBag)` here: its meaning
binds the meaning of the inner query. -/
def QuerySource.joinBag (context : EvalContext) (database : Database) (initial : Option Database)
    (state : SourceBag) (join : QuerySource) : Option SourceBag :=
  let withTable := fun (table : Table) => state.joinCandidates context join
    table.shape.columns.length (Bag.ofList (table.rows.map Row.values))
  match join.source with
  | .table position => (database.table position).map withTable
  | .initialTable position => (initial.bind (·.table position)).map withTable
  | .each json path => some { state with
      rows := state.rows.flatMap fun row =>
        joinRowBag context join eachWidth (Bag.ofList (eachCandidates context json path row)) row,
      width := state.width + eachWidth,
      fault := if (state.rows.filter (eachFails context json path)).card == 0 then state.fault
        else state.fault.join .may }
  | .subquery .. => none
  | .pragma pragma => (pragma.rowsOn database).map fun rows =>
      state.joinCandidates context join pragma.width (Bag.ofList rows)

/-- For each context, database, initial database, source rows {lit}`state` and source
{lit}`join` that is not a derived source: the bag form of {name}`QuerySource.join` is
{name}`QuerySource.joinBag` of the bag form of {lit}`state`. Both give none together, for a
missing table or pragma rows that the model does not give. Proof sketch: {name}`ofList_joinRows`
and {name}`ofList_sourceRows` for a table and a pragma; {name}`ofList_joinRow` for each row of
{lit}`json_each`, and a filter of a list is empty exactly when no row passes. -/
theorem join_toBag (context : EvalContext) (database : Database) (initial : Option Database)
    (state : SourceRows) (join : QuerySource) (plain : join.source.isSubquery = false) :
    (QuerySource.join context database initial state join).map SourceRows.toBag =
      QuerySource.joinBag context database initial state.toBag join := by
  unfold QuerySource.join QuerySource.joinBag
  cases source : join.source with
  | table position | initialTable position =>
    simp only [Option.map_map]
    congr 1
    funext table
    simp [SourceBag.joinCandidates, SourceRows.toBag, QuerySource.joinTable, ofList_joinRows,
      ofList_sourceRows]
  | each json path =>
    have rows : (fun row => joinRowBag context join eachWidth
        (Bag.ofList (eachCandidates context json path row)) row) =
        fun row => Bag.ofList (joinRow context join eachWidth (eachCandidates context json path row)
          row) := funext fun row => (ofList_joinRow ..).symm
    simp only [Option.map_some, SourceRows.toBag, Bag.filter_ofList, Bag.card_ofList,
      Option.some.injEq, SourceBag.mk.injEq, rows, Bag.flatMap_ofList_ofList, List.flatMap_map,
      List.any_map]
    refine ⟨rfl, trivial, ?_, trivial⟩
    rw [any_eq_filter_length]
    show (if (!((state.rows.filter (eachFails context json path)).length == 0)) = true
      then _ else _) = _
    by_cases empty : ((state.rows.filter (eachFails context json path)).length == 0) = true <;>
      simp [empty]
  | subquery index width => simp [source, Source.isSubquery] at plain
  | pragma pragma =>
    simp only [Option.map_map]
    congr 1
    funext rows
    simp [SourceBag.joinCandidates, SourceRows.toBag, ofList_joinRows]

/-- For each context, database, initial database, list of sources without a derived source and
source rows {lit}`state`: the bag form of the fold of {name}`QuerySource.join` over the sources is
the fold of {name}`QuerySource.joinBag` from the bag form of {lit}`state`. So when the width, fault
and outer cells of {lit}`state` and the other inputs stay the same, a permutation of the rows of
{lit}`state` or of the rows of a source does not change the bag of the source rows.
Proof sketch: induction on the sources with {name}`join_toBag`. -/
theorem foldlM_join_toBag (context : EvalContext) (database : Database)
    (initial : Option Database) : ∀ (sources : List QuerySource) (state : SourceRows),
    sources.all (!·.source.isSubquery) = true →
    (sources.foldlM (QuerySource.join context database initial) state).map SourceRows.toBag =
      sources.foldlM (QuerySource.joinBag context database initial) state.toBag
  | [], _, _ => rfl
  | join :: rest, state, plain => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at plain
    simp only [List.foldlM_cons]
    rw [← join_toBag context database initial state join plain.1]
    cases QuerySource.join context database initial state join with
    | none => rfl
    | some next => exact foldlM_join_toBag context database initial rest next plain.2

/-- For each context, query without a derived source, database and initial database: the bag
form of {name}`Query.source` is the fold of {name}`QuerySource.joinBag` over the sources of the
query, from the bag of the one row without cells. Proof sketch: {name}`foldlM_join_toBag`. -/
theorem Query.source_toBag (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (plain : query.sources.all (!·.source.isSubquery) = true) :
    (query.source context database initial).map SourceRows.toBag =
      query.sources.foldlM (QuerySource.joinBag context database initial)
        ⟨Bag.ofList [[]], 0, .none, []⟩ :=
  foldlM_join_toBag context database initial query.sources _ plain

end Belay.Sqlite.Model.Resolved
