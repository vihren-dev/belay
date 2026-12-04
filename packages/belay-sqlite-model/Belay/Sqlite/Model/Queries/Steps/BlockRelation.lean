import Belay.Sqlite.Model.Queries.Steps.BlockStep

set_option doc.verso true

/-! The block relation describes results over a bag of source rows. It connects the choices of
the group readers to DISTINCT, ORDER BY and the window. The final theorem shows that the
composed block step permits exactly these results. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-- The possible values of one result column in the context of its group. A scalar
expression reads one row. An aggregate reads the group under {name}`callMeaning`. -/
def columnMeaning (context readers : EvalContext) (rows : Bag (List Value)) :
    Output → ND Value
  | .scalar expression => readerMeaning [] (expression.eval readers ·) rows
  | .aggregate call => callMeaning context call rows

/-- Values of a sort term that reads a group. An expression reads one row. An output
reference has a NULL placeholder until {name}`Query.sortValues` reads the result columns. -/
def termMeaning (readers : EvalContext) (rows : Bag (List Value)) (term : SortTerm) : ND Value :=
  match term.key with
  | .expression expression => readerMeaning [] (expression.eval readers ·) rows
  | .output _ => pure .null

/-- The possible decisions of the HAVING condition. An absent condition keeps the group. -/
def havingMeaning (readers : EvalContext) (rows : Bag (List Value)) : Option Expr → ND Bool
  | some expression => readerMeaning [] (fun row => truthy (expression.eval readers row)) rows
  | none => pure true

/-- The possible records of a group. Each shared aggregate call has one value in the context
of the readers. Each result column, sort expression, and HAVING condition chooses its input
independently. A rejected group gives {lean}`(none : Option Record)`. -/
def Query.groupMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Option Record) := do
  let values ← query.groupCalls.mapM fun call => callMeaning context call rows
  let readers := query.readersContext context values
  query.readersOutcome <$> fun parts =>
    (query.columns.mapM (columnMeaning context readers rows) parts.1.1 ∧
      query.orderBy.mapM (termMeaning readers rows) parts.1.2) ∧
      havingMeaning readers rows query.having parts.2

/-- The records before DISTINCT. For an aggregate query each group contributes its record
if HAVING keeps it. For a plain query each source row contributes one record. -/
def Query.recordsMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Bag Record) :=
  if query.aggregate then do
    let groups ← groupsMeaning context query rows
    Bag.filterMap id <$> groups.traverse (query.groupMeaning context)
  else pure (rows.map (query.rowRecord context))

/-- The permitted rankings of a block with a bound window. WHERE filters source rows.
DISTINCT can choose a record for each visible row class. ORDER BY ranks those records with
their sort keys before the window and the projection of the visible cells. -/
def Query.blockMeaning (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    ND (Ranked (List Value)) := do
  let found ← query.recordsMeaning context (rows.filter (wherePasses context query))
  let kept ← match query.distinct with
    | some collations => found.distinct (sameRecord collations)
    | none => pure found
  let ranked ← Ranked.rank query.recordOrder kept
  Ranked.map Prod.fst <$> ranked.window query.offset query.limit

open Belay.Sqlite.Model.Certificates

/-- Each group permits the same optional records under the independent readers and the
composed group step. Proof sketch: each column and sort term reads the same input after
discarding its position. Both forms share the values of the hidden aggregate calls. -/
private theorem groupMeaning_eq (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    (groupRecordStep context query).meaning rows = query.groupMeaning context rows := by
  change (composedGroupStep context query).meaning rows = _
  rw [composedGroupStep, Step.once_meaning]
  unfold Query.groupMeaning
  simp only [groupCallsStep, Step.all, List.mapM_map]
  apply congrArg (_ >>= ·)
  funext values
  unfold groupBlock Step.mapOut readersParts Step.pair Step.all
  apply congrArg (_ <$> ·)
  funext parts
  simp only [List.mapM_map]
  let readers := query.readersContext context values
  have column (p : Output × Nat) :
      (columnStep context query readers p).meaning rows =
        columnMeaning context readers rows p.1 := by
    rcases p with ⟨_ | _, _⟩ <;> rfl
  have term (p : SortTerm × Nat) :
      (termStep context query readers p).meaning rows = termMeaning readers rows p.1 := by
    rcases p with ⟨⟨_ | _, _, _⟩, _⟩ <;> rfl
  congr 2
  · have eq := List.mapM_map (f := Prod.fst) (g := columnMeaning context readers rows)
      (l := query.columns.zipIdx)
    rw [List.zipIdx_map_fst] at eq
    rw [eq]
    exact congrFun (congrArg (fun f => query.columns.zipIdx.mapM f) (funext column)) _
  · have eq := List.mapM_map (f := Prod.fst) (g := termMeaning readers rows)
      (l := query.orderBy.zipIdx)
    rw [List.zipIdx_map_fst] at eq
    rw [eq]
    exact congrFun (congrArg (fun f => query.orderBy.zipIdx.mapM f) (funext term)) _
  · cases query.having <;> rfl

/-- For every context, query and bag, the records step and the record relation permit
the same bags of records. Proof sketch: a plain query maps the rows. For an aggregate query,
use the equality of the group relations at every group. -/
private theorem recordsMeaning_eq (context : EvalContext) (query : Query)
    (rows : Bag (List Value)) :
    (recordsStep context query).meaning rows = query.recordsMeaning context rows := by
  unfold recordsStep Query.recordsMeaning
  cases h : query.aggregate with
  | false => rfl
  | true =>
    simp only [ite_true]
    show Bag.filterMap id <$> (groupsMeaning context query rows >>= _) = _
    rw [map_bind]
    congr 1
    funext grouped
    change Bag.filterMap id <$> grouped.traverse (groupRecordStep context query).meaning = _
    rw [show (groupRecordStep context query).meaning = query.groupMeaning context from
      funext (groupMeaning_eq context query)]

/-- For every context, query and bag of source rows, the block step permits exactly the
rankings of {name}`Query.blockMeaning`. Proof sketch: WHERE filters the bag, the records
relations agree and the same DISTINCT, rank, window and projection follow. -/
theorem Query.blockMeaning_eq (context : EvalContext) (query : Query) (rows : Bag (List Value)) :
    (query.blockStep context).meaning rows = query.blockMeaning context rows := by
  change ((pure (rows.filter (wherePasses context query)) : ND _) >>=
    (recordsStep context query).meaning) >>= _ = _
  rw [pure_bind, recordsMeaning_eq]
  unfold Query.blockMeaning
  apply congrArg (_ >>= ·)
  funext found
  change (Ranked.map Prod.fst <$> (_ >>= fun records =>
    Ranked.rank query.recordOrder records >>= fun ranked => ranked.window query.offset query.limit))
      = _
  simp only [map_bind]
  cases query.distinct <;> rfl

end Belay.Sqlite.Model.Resolved
