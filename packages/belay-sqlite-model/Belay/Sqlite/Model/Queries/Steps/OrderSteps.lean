import Belay.Sqlite.Model.Queries.Evaluation.QueryResults
import Belay.Sqlite.Model.Queries.Evaluation.PossibleResultsLaws
import Belay.Sqlite.Model.Certificates.OrderTail

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-!
# DISTINCT, ORDER BY, OFFSET and LIMIT of a query block as steps

The steps of a block after its records ({name}`records`) are the tail of
{name}`Certificates.Step.orderTail`: {lit}`SELECT DISTINCT` under the collations of the result
columns ({lit}`sameRecord`), ORDER BY with {name}`Query.recordOrder`, the window of
{lit}`OFFSET` and {lit}`LIMIT`, and the result row of each record. Its choice is the pair of the
{lit}`distinct` and {lit}`ties` fields of a block certificate. The tail is lawful for each query
({lit}`Query.orderTail_lawful`). Its certainty test ({lit}`Query.orderTailCertainty`) is true
when each class of DISTINCT has one distinct record ({name}`Certificates.Step.classesSingle`)
and each tie group that the window cuts has equal records.
-/

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- Whether two records are in one class of {lit}`SELECT DISTINCT` under the collations
{lit}`collations`: their result rows compare equal ({name}`sameOutput`). The sort values are not
compared. -/
def sameRecord (collations : List Collation) (first second : Record) : Bool :=
  sameOutput collations first.1 second.1

/-- For all collations and records: the records of {lit}`SELECT DISTINCT`
({name}`distinctRecords`) are the first record of each class under {name}`sameRecord`
({name}`Bag.firstOfEach`). Both are the same fold. -/
theorem distinctRecords_eq (collations : List Collation) (found : List Record) :
    distinctRecords collations found = Bag.firstOfEach (sameRecord collations) found := rfl

/-- The tail of a query block after its records: DISTINCT under {name}`sameRecord` of the
collations of {lit}`SELECT DISTINCT`, ORDER BY with {name}`Query.recordOrder`, the window of
{lit}`Query.offset` and {lit}`Query.limit`, and the result row of each record. -/
def Query.orderTail (query : Query) :
    Step (List Record) (Option (List Record) × List (List Record)) (List (List (List Value)))
      (Bag Record) (Ranked (List Value)) :=
  Step.orderTail (query.distinct.map sameRecord) query.recordOrder query.offset query.limit
    Prod.fst

/-- For each query: the tail is lawful. For each list of records, the tail on their bag permits a
ranking of result rows exactly when it is the bags of result rows of the tie groups of the run
of some valid choice of a DISTINCT arrangement and tie arrangements, in group order; and the
default choice is valid
({name}`Step.lawful_orderTail`, with {name}`Query.recordOrder_total` and
{name}`Query.recordOrder_trans`). -/
theorem Query.orderTail_lawful (query : Query) : query.orderTail.Lawful :=
  Step.lawful_orderTail _ query.recordOrder_total query.recordOrder_trans _ _ _

/-- The certainty test of the tail of a query ({name}`CertaintyTest.orderTail`): when it is true
on the records, all valid choices show the same ranking. -/
def Query.orderTailCertainty (query : Query) : CertaintyTest query.orderTail :=
  CertaintyTest.orderTail _ query.recordOrder_total query.recordOrder_trans _ _ _

/-- For each query and list of records {lit}`found`: the certainty test of the tail is the
DISTINCT test on {lit}`found` and the window test ({name}`Step.windowCertain`) on the tie groups
of the default DISTINCT run. With {lit}`SELECT DISTINCT`, the DISTINCT test is that each class
has one distinct record, comparing whole records ({name}`Step.classesSingle`); without it, the
test is true. -/
theorem Query.orderTailCertainty_test (query : Query) (found : List Record) :
    query.orderTailCertainty.test found =
      ((match query.distinct with
        | some collations => Step.classesSingle (sameRecord collations) found
        | none => true) &&
        Step.windowCertain query.offset query.limit (Ranked.rankLists query.recordOrder
          ((Step.distinctOr (query.distinct.map sameRecord)).sample found))) := by
  rw [Query.orderTailCertainty, CertaintyTest.orderTail_test]
  cases query.distinct <;> rfl

/-- For each query and list of records {lit}`found`: the default run of DISTINCT is the
evaluator's: the first record of each class in the order of {lit}`found` with
{lit}`SELECT DISTINCT` ({name}`distinctRecords`), and {lit}`found` without it. -/
theorem Query.distinctOr_sample (query : Query) (found : List Record) :
    (Step.distinctOr (query.distinct.map sameRecord)).sample found =
      match query.distinct with
      | some collations => distinctRecords collations found
      | none => found := by
  cases query.distinct <;> rfl

end Belay.Sqlite.Model.Resolved
