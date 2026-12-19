module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.SelectCompoundRulesLaws
import all Belay.Sqlite.Model.Query.Eval.SelectWindowRulesLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryResults

public section

set_option doc.verso true

/-! Readiness of compound queries after binding parameters. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- For every context, query that is the compound {lit}`compound` and rows, the rows of the
query's records ({name}`Query.uniqueRecords`) are the rows of the compound for the first row
({name}`Compound.rows`), in order. Proof sketch: {name}`Query.compoundRecords` pairs each row of the
compound with its sort keys. -/
theorem Query.uniqueRecords_compound (context : EvalContext) {query : Query} {compound : Compound}
    (shape : query.compound = some compound) (rows : List (List Value)) :
    (query.uniqueRecords context rows).map Prod.fst = compound.rows context (rows.headD []) := by
  simp [Query.uniqueRecords, shape, Query.compoundRecords, Query.compoundRecord,
    Compound.rows, Function.comp_def]

/-- Compound result rule: for every context, query that is the compound {lit}`compound` with
{lit}`OFFSET` 0 and no {lit}`LIMIT`, rows, result that the model permits
({name}`Query.possibleResults`) and list {lit}`L` that the result permits
({name}`Bags.Ranked.arrange`), {lit}`L` is a permutation of the rows of the compound for the
first row ({name}`Compound.rows`). Proof sketch: {name}`Query.perm_of_mem_possibleResults` and
{name}`Query.uniqueRecords_compound`. -/
theorem Query.perm_of_mem_possibleResults_compound {context : EvalContext} {query : Query} {compound : Compound}
    (shape : query.compound = some compound) (offset : query.offset = 0) (limit : query.limit = none)
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    L.Perm (compound.rows context (rows.headD [])) :=
  Query.uniqueRecords_compound context shape rows ▸ Query.perm_of_mem_possibleResults offset limit member arranged

end Resolved

end Belay.Sqlite.Model
