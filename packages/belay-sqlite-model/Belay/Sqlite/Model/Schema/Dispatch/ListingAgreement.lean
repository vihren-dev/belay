import Belay.Sqlite.Model.Schema.Dispatch.ExpressionAgreement
import Belay.Sqlite.Model.Schema.Dispatch.ExpressionListings

set_option doc.verso true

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

/-- At every budget, agreeing sources give the same list in the same order, including
the decision to use the sample. The single descriptor reads one of the observed queries.
Its size test and its join therefore give equal inputs. -/
theorem ExpressionRoot.listings_agree {q : Query} (p : ExpressionRoot q) (ctx : EvalContext)
    (subs : ∀ t ∈ p.subs, Query.Agrees a b x y t) (fuel : Nat) :
    p.listings ctx a x fuel = p.listings ctx b y fuel := by
  unfold listings
  split <;> try rfl
  rename_i body one
  have own := subs body.query (List.mem_of_getElem? (p.checked body (by simp [one])).1)
  simp only [subqueryContext, Query.concatInputs, body.query.scanSize_agrees own,
    fun context => body.query.joinOccurrences_agrees context body.query.sources own]

end Belay.Sqlite.Model.Resolved
