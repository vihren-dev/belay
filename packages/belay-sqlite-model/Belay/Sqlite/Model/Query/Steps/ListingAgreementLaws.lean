module

import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockListable
import all Belay.Sqlite.Model.Query.Steps.ExpressionAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodyListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.OccurrenceAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.SubqueryContext
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.SourceAgreementLaws

public section

set_option doc.verso true

/-! Agreement of the listed rankings on equal input rows. -/

namespace Belay.Sqlite.Model.Resolved
variable {a b : Database} {x y : Option Database}

/-- Equal source observations give the same row and width bounds. The table observation
includes its shape and stored rows in its selected database. -/
theorem Query.scanSize_agrees (q : Query) (own : Query.Agrees a b x y q) :
    q.scanSize a x = q.scanSize b y := by
  unfold scanSize
  split <;> try rfl
  · rename_i i shape
    have same := own ⟨.inner,.table i,none⟩ (by simp [shape])
    change a.table i = b.table i at same
    rw [same]
  · rename_i i shape
    have same := own ⟨.inner,.initialTable i,none⟩ (by simp [shape])
    change x.bind (·.table i) = y.bind (·.table i) at same
    rw [same]

/-- When the root sources and all supplied body sources agree, every budget gives the same
list in the same order or declines on both databases. The root scan gives the same keys
and size. At each key the descriptor reads equal inputs on equal sample stacks. -/
theorem ExpressionRoot.listings_agree {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (root : Query.Agrees a b x y q) (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) (fuel : Nat) :
    p.listings ctx a x fuel = p.listings ctx b y fuel := by
  unfold listings
  apply congrArg (Option.filter _)
  congr 1
  · unfold concatListings
    split <;> try rfl
    rename_i body one
    have own := subs body.query (List.mem_of_getElem? (p.checked body (by simp [one])).1)
    simp only [subqueryContext, Query.concatInputs, body.query.scanSize_agrees own,
      fun context => body.query.joinOccurrences_agrees context body.query.sources own]

  · funext _
    unfold keyListings
    split <;> try rfl
    rename_i body one
    have all := p.body_all _ subs body (by simp [one])
    have sample := congrArg (fun ls : List EvalContext => (ls.headD ctx).subqueries)
      (p.sampleLevels_agree ctx subs (body.height + 1))
    change p.read [] a x _ = p.read [] b y _ at sample
    have inputs (key fuel) :
        body.inputArrangements (p.levels ctx a x [] body.height) a x key fuel =
          body.inputArrangements (p.levels ctx b y [] body.height) b y key fuel := by
      rw [p.sampleLevels_agree ctx subs]
      unfold ExpressionBody.inputArrangements ExpressionBody.fixedInputs ExpressionBody.cutInputs
      cases p.levels ctx b y [] body.height with
      | nil => rfl
      | cons c tail =>
        cases tail with
        | nil =>
          simp only [body.tree.onlyRankings_agrees c all _ (some []),
            body.query.joinOccurrences_agrees c body.query.sources all.1]
        | cons d ds =>
          simp only [body.tree.onlyRankings_agrees c all _ (some (d :: ds)),
            body.children.onlyRankings_agrees d all.2.1 _ (some ds),
            body.children.run_agrees d all.2.1 _ _ (some ds),
            body.query.joinOccurrences_agrees c body.query.sources all.1]
    simp only [p.totalReads_agrees ctx subs, q.scanSize_agrees root,
      q.joinOccurrences_agrees ctx q.sources root, inputs, sample]

end Belay.Sqlite.Model.Resolved
