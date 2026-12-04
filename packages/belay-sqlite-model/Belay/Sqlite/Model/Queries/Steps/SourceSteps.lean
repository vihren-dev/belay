import Belay.Sqlite.Model.Queries.Steps.SourceBags

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# FROM, joins and WHERE as steps that do not choose

The source rows of a query block and its {lit}`WHERE` filter are steps without a choice
({name}`Certificates.Step.det`). The join step and the {lit}`WHERE` step are lawful for all
inputs; the step of all sources is lawful when no source is a derived source. A lawful step: its
list function gives a list of the bag that its bag function gives from the bags of its inputs. So
a certificate has no choice for the order of a table scan, of the rows so far, or of the pairs of
a join: later steps read only bags.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The join of the rows so far with the rows of one source, as a step without a choice: its input
is the list of the rows so far and the list of the candidate rows, its evaluator is
{name}`joinRows`, and its meaning is {name}`joinRowsBag` of the bags of the two lists. -/
def joinStep (context : EvalContext) (leftWidth : Nat) (join : QuerySource) (width : Nat)
    (outer : List Value) :
    Step (List (List Value) × List (List Value)) Unit (List (List Value))
      (Bag (List Value) × Bag (List Value)) (Bag (List Value)) :=
  Step.det (fun lists => (Bag.ofList lists.1, Bag.ofList lists.2)) Bag.ofList
    (fun bags => pure (joinRowsBag context leftWidth bags.1 join width bags.2 outer))
    (fun lists => joinRows context leftWidth lists.1 join width lists.2 outer)

/-- For each context, widths, join and outer cells: {name}`joinStep` is lawful. Proof sketch:
{name}`Certificates.Step.lawful_det` and {name}`ofList_joinRows`. -/
theorem joinStep_lawful (context : EvalContext) (leftWidth : Nat) (join : QuerySource)
    (width : Nat) (outer : List Value) : (joinStep context leftWidth join width outer).Lawful :=
  (Step.lawful_det ..).mpr fun lists => by rw [ofList_joinRows]

/-- The sources of a block, joined in written order, as a step without a choice: its input is the
source rows before the first source, its evaluator is the fold of {name}`QuerySource.join`, and its
meaning is the fold of {name}`QuerySource.joinBag` from the bag form of the input.
{lit}`fromStep_lawful` gives the law when no source is a derived source. For other lists the law
can fail: for a derived source the meaning gives none, but the evaluator can give rows. -/
def fromStep (context : EvalContext) (database : Database) (initial : Option Database)
    (sources : List QuerySource) :
    Step SourceRows Unit (Option SourceRows) SourceBag (Option SourceBag) :=
  Step.det SourceRows.toBag (Option.map SourceRows.toBag)
    (fun state => pure (sources.foldlM (QuerySource.joinBag context database initial) state))
    (fun state => sources.foldlM (QuerySource.join context database initial) state)

/-- For each context, database, initial database and list of sources without a derived source:
{name}`fromStep` is lawful. A derived source is not covered: its meaning binds the meaning of the
inner query. Proof sketch: {name}`Certificates.Step.lawful_det` and
{name}`foldlM_join_toBag`. -/
theorem fromStep_lawful (context : EvalContext) (database : Database) (initial : Option Database)
    (sources : List QuerySource) (plain : sources.all (!·.source.isSubquery) = true) :
    (fromStep context database initial sources).Lawful :=
  (Step.lawful_det ..).mpr fun state => by
    show pure _ = pure _
    rw [foldlM_join_toBag context database initial sources state plain]

/-- Whether a row passes the {lit}`WHERE` condition of a query: each condition is true on it. -/
def wherePasses (context : EvalContext) (query : Query) (row : List Value) : Bool :=
  query.filter.all fun condition => truthy (condition.eval context row)

/-- The {lit}`WHERE` filter of a query as a step without a choice: its evaluator is
{name}`filtered`, and its meaning is {name}`Bag.filter` by {name}`wherePasses`. -/
def whereStep (context : EvalContext) (query : Query) :
    Step (List (List Value)) Unit (List (List Value)) (Bag (List Value)) (Bag (List Value)) :=
  Step.det Bag.ofList Bag.ofList (fun rows => pure (rows.filter (wherePasses context query)))
    (filtered context query)

/-- For each context and query: {name}`whereStep` is lawful. Proof sketch:
{name}`Certificates.Step.lawful_det` and {name}`Bag.filter_ofList`. -/
theorem whereStep_lawful (context : EvalContext) (query : Query) :
    (whereStep context query).Lawful :=
  (Step.lawful_det ..).mpr fun _ => rfl

end Belay.Sqlite.Model.Resolved
