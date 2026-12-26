module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CollectionLaws
import all Belay.Sqlite.Model.Query.Calm.PragmaRun
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-!
# Joins over bags

This module gives the bag forms of the join functions of {lit}`QueryOperations`. The bag of each list
that a list function gives is the bag function of the bags of its inputs ({lit}`ofList_joinRows`).
So the order of the left rows and of the candidate rows does not change how many times each joined
row occurs ({lit}`joinRows_perm`).
-/

/-- The rows of a join for one left row, over a bag of candidate rows: the concatenation of
{lit}`row` with each candidate for which the {lit}`ON` condition is true. It is the bag form of
{name}`joinMatches`. -/
def joinMatchesBag (context : EvalContext) (row : List Value) (join : QuerySource)
    (candidates : Bag (List Value)) : Bag (List Value) :=
  (candidates.filter fun cells => join.matches context (row ++ cells)).map (row ++ ·)

/-- For each context, left row, join and list of candidates: the bag of {name}`joinMatches` is
{name}`joinMatchesBag` of the bag of the candidates. Proof sketch: a filter map with a test is a
filter followed by a map; induction on the candidates. -/
theorem ofList_joinMatches (context : EvalContext) (row : List Value) (join : QuerySource)
    (candidates : List (List Value)) :
    Bag.ofList (joinMatches context row join candidates) =
      joinMatchesBag context row join (Bag.ofList candidates) := by
  simp only [joinMatchesBag, Bag.filter_ofList, Bag.map_ofList, joinMatches]
  congr 1
  induction candidates with
  | nil => rfl
  | cons cells rest ih =>
    by_cases passes : join.matches context (row ++ cells) = true <;>
      simp [passes, ih]

/-- For each test and list: some row of the list passes the test if and only if the filter of the
list by the test is not empty. Proof sketch: induction on the list. -/
theorem any_eq_filter_length {α : Type} (passes : α → Bool) (l : List α) :
    l.any passes = !((l.filter passes).length == 0) := by
  induction l with
  | nil => rfl
  | cons row rest ih => by_cases first : passes row = true <;> simp_all

/-- The rows that one left row gives in a join, over a bag of candidate rows with {lit}`width`
cells. For an inner or a right join: {name}`joinMatchesBag`. For a left or a full join: the same
bag when it has a row, and else the bag of one row, {lit}`row` with {lit}`width` NULL cells (the
outer-join rule). It is the bag form of {name}`joinRow`. -/
def joinRowBag (context : EvalContext) (join : QuerySource) (width : Nat)
    (candidates : Bag (List Value)) (row : List Value) : Bag (List Value) :=
  match join.kind with
  | .inner | .right => joinMatchesBag context row join candidates
  | .left | .full =>
    if (joinMatchesBag context row join candidates).card = 0 then
      Bag.ofList [row ++ List.replicate width .null]
    else joinMatchesBag context row join candidates

/-- For each context, join, width, list of candidates and left row: the bag of {name}`joinRow` is
{name}`joinRowBag` of the bag of the candidates. Proof sketch: {name}`ofList_joinMatches`; a list
is empty exactly when its bag has no row. -/
theorem ofList_joinRow (context : EvalContext) (join : QuerySource) (width : Nat)
    (candidates : List (List Value)) (row : List Value) :
    Bag.ofList (joinRow context join width candidates row) =
      joinRowBag context join width (Bag.ofList candidates) row := by
  unfold joinRow joinRowBag
  rw [← ofList_joinMatches]
  cases kind : join.kind <;> simp only [List.isEmpty_iff, Bag.card_ofList,
    List.length_eq_zero_iff] <;> split <;> rfl

/-- The candidate rows that no row of the bag {lit}`left` matches: those for which the bag of the
left rows whose concatenation with the candidate passes the {lit}`ON` condition has no row. It is
the bag form of {name}`unmatchedRight`. -/
def unmatchedRightBag (context : EvalContext) (left : Bag (List Value)) (join : QuerySource)
    (candidates : Bag (List Value)) : Bag (List Value) :=
  candidates.filter fun cells =>
    (left.filter fun row => join.matches context (row ++ cells)).card == 0

/-- For each context, list of left rows, join and list of candidates: the bag of
{name}`unmatchedRight` is {name}`unmatchedRightBag` of the bags of the two lists. Proof sketch: no
row of a list passes a test exactly when the filter of the list by the test is empty. -/
theorem ofList_unmatchedRight (context : EvalContext) (left : List (List Value))
    (join : QuerySource) (candidates : List (List Value)) :
    Bag.ofList (unmatchedRight context left join candidates) =
      unmatchedRightBag context (Bag.ofList left) join (Bag.ofList candidates) := by
  simp only [unmatchedRightBag, unmatchedRight, Bag.filter_ofList, Bag.card_ofList]
  congr 2
  funext cells
  rw [any_eq_filter_length, Bool.not_not]

/-- The rows of a join over bags: for a left bag with {lit}`leftWidth` cells and a bag of candidate
rows with {lit}`width` cells, the union over the left rows of {name}`joinRowBag`; for a right or a
full join, also each row of {name}`unmatchedRightBag` after the cells {lit}`outer` and NULL up to
{lit}`leftWidth` cells. It is the bag form of {name}`joinRows`, with {name}`Bag.flatMap` for the
pairs and the outer-join rule for unmatched rows. -/
def joinRowsBag (context : EvalContext) (leftWidth : Nat) (left : Bag (List Value))
    (join : QuerySource) (width : Nat) (candidates : Bag (List Value)) (outer : List Value) :
    Bag (List Value) :=
  left.flatMap (joinRowBag context join width candidates) ++ match join.kind with
    | .right | .full => (unmatchedRightBag context left join candidates).map
        ((outer ++ List.replicate (leftWidth - outer.length) .null) ++ ·)
    | .inner | .left => Bag.ofList []

/-- For each context, widths, list of left rows, join, list of candidates and outer cells: the bag
of {name}`joinRows` is {name}`joinRowsBag` of the bags of the two lists. So the bag of the rows of a
join depends only on the bags of its inputs, not on their order. Proof sketch:
{name}`ofList_joinRow` for each left row, {name}`Bag.flatMap_ofList_ofList` for the union, and
{name}`ofList_unmatchedRight`. -/
theorem ofList_joinRows (context : EvalContext) (leftWidth : Nat) (left : List (List Value))
    (join : QuerySource) (width : Nat) (candidates : List (List Value)) (outer : List Value) :
    Bag.ofList (joinRows context leftWidth left join width candidates outer) =
      joinRowsBag context leftWidth (Bag.ofList left) join width (Bag.ofList candidates) outer := by
  have rows : joinRowBag context join width (Bag.ofList candidates) =
      fun row => Bag.ofList (joinRow context join width candidates row) :=
    funext fun row => (ofList_joinRow context join width candidates row).symm
  unfold joinRows joinRowsBag
  rw [rows, Bag.flatMap_ofList_ofList, ← ofList_unmatchedRight]
  cases join.kind <;> simp

/-- For all lists of left rows and of candidates, and permutations of each: the rows of
{name}`joinRows` over the permutations are a permutation of the rows over the lists. The order of
the rows of a table scan and of the rows so far changes only the order of the joined rows.
Proof sketch: {name}`ofList_joinRows` on both sides, with equal bags of the inputs. -/
theorem joinRows_perm (context : EvalContext) (leftWidth : Nat) {left left' : List (List Value)}
    (join : QuerySource) (width : Nat) {candidates candidates' : List (List Value)}
    (outer : List Value) (leftPerm : left.Perm left')
    (candidatesPerm : candidates.Perm candidates') :
    (joinRows context leftWidth left join width candidates outer).Perm
      (joinRows context leftWidth left' join width candidates' outer) := by
  rw [← Bag.ofList_eq_iff, ofList_joinRows, ofList_joinRows, Bag.ofList_eq_iff.mpr leftPerm,
    Bag.ofList_eq_iff.mpr candidatesPerm]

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
  | .rowidTable position => (database.table position).map fun table =>
    state.joinCandidates context join (table.shape.columns.length + 1)
      (Bag.ofList (table.rows.map fun r => r.values ++ [.integer r.rowid]))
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
  | rowidTable position =>
    simp only [Option.map_map]
    congr 1
    funext table
    have same := show Bag.ofList (table.scanRows.map fun r => r.values ++ [.integer r.rowid]) =
        Bag.ofList (table.rows.map fun r => r.values ++ [.integer r.rowid]) from by
      apply Bag.ofList_eq_iff.mpr
      unfold Table.scanRows
      split <;> exact (Bags.stableSort_perm _ _).map _
    simp [SourceBag.joinCandidates, SourceRows.toBag, ofList_joinRows, same]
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

/-! Give a derived source its own child relation so each use can choose its own result. -/

open Bags

/-- The possible source states after one join. For a derived source, the caller supplies the
child relation for this occurrence. The index imposes no condition on that relation. Choose
a child ranking for the enclosing cells and join its bag. If the child permits no ranking,
the join permits no state. For any other source, use {name}`QuerySource.joinBag`. A missing
table or unavailable pragma has no possible state. -/
def QuerySource.sourceMeaning (context : EvalContext) (database : Database)
    (initial : Option Database) (state : SourceBag) (join : QuerySource)
    (child : List Value → ND (Ranked (List Value))) : ND SourceBag :=
  match join.source with
  | .subquery _ width =>
    (fun r => state.joinCandidates context join width (Ranked.toBag r)) <$> child state.outer
  | .table _ | .rowidTable _ | .initialTable _ | .each .. | .pragma _ =>
    fun next => join.joinBag context database initial state = some next

/-- For every source other than a derived query, a state is permitted exactly when
{name}`QuerySource.joinBag` returns it. The child relation can be empty.
Proof sketch: inspect the source kind. Each base source uses the bag join directly. -/
theorem QuerySource.sourceMeaning_plain_iff (context : EvalContext) (db : Database)
    (initial : Option Database) (state : SourceBag) (join : QuerySource)
    (plain : join.source.isSubquery = false) (child : List Value → ND (Ranked (List Value)))
    (next : SourceBag) : join.sourceMeaning context db initial state child next ↔
      join.joinBag context db initial state = some next := by
  cases h : join.source <;> simp_all [QuerySource.sourceMeaning, Source.isSubquery]

/-- For any source state, join and list of child rows, joining those rows in the executable
order gives the bag join of their bag. Proof sketch: {name}`ofList_joinRows` preserves the
rows, and both joins update only the rows and width. -/
theorem SourceRows.joinCandidates_toBag (state : SourceRows) (context : EvalContext)
    (join : QuerySource) (width : Nat) (rows : List (List Value)) :
    ({ state with
        rows := joinRows context state.width state.rows join width rows state.outer,
        width := state.width + width } : SourceRows).toBag =
      state.toBag.joinCandidates context join width (Bag.ofList rows) := by
  simp [SourceRows.toBag, SourceBag.joinCandidates, ofList_joinRows]

/-- Every state permitted for a derived source is the bag join for some permitted child ranking.
Conversely each such join is permitted. Proof sketch: expose the witness of the child relation. -/
theorem QuerySource.sourceMeaning_derived_iff (context : EvalContext) (db : Database)
    (initial : Option Database) (state : SourceBag) (join : QuerySource) {index width : Nat}
    (derived : join.source = .subquery index width)
    (child : List Value → ND (Ranked (List Value))) (next : SourceBag) :
    join.sourceMeaning context db initial state child next ↔ ∃ r, child state.outer r ∧
      next = state.joinCandidates context join width r.toBag := by
  simp only [QuerySource.sourceMeaning, derived, ND.map_apply]

end Belay.Sqlite.Model.Resolved
