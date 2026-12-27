module

public import Belay.Sqlite.Model.Query.Eval.ProductionLaws
import Belay.Sqlite.Model.Query.Eval.ScanLaws
import Belay.Sqlite.Model.Bags.CanonicalLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import all Belay.Sqlite.Model.Query.Eval.Production
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs

public section

set_option doc.verso true

/-! Relate the stable sample of an unordered CTAS to every permitted
arrangement, including when the ordinary listing exceeds its budget. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- For any context, source and query with a fault-free settled run,
a successful production without a failure contains precisely the
settled run's rows. Faults and missing productions give no conclusion.
Proof sketch: a mismatch or overflow cannot produce a normal result. -/
private theorem Query.productionOver_rows (q : Query) (ctx : EvalContext) (src : SourceRows)
    (safe : (q.settledRun ctx src.rows).fault = .none)
    {rows : List (List Value)}
    (ok : q.productionOver ctx src true = some ⟨rows, none⟩) :
    rows = (q.settledRun ctx src.rows).rows := by
  simp only [productionOver, safe] at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
  split at ok
  · split at ok <;> cases ok
  simp at ok
  exact ok.symm

/-- For every query, context and source with no compound or window
parameters, suppose the settled run has no fault and a successful
production ends normally. Its rows equal {name}`Query.results` with
the default certificate. For example, an empty production yields the
empty result. Failed premises give no guarantee.
Proof sketch: the settlement check can change only the fault. The
literal window binds to the same query. -/
theorem Query.copy_sample_rows (q : Query) (ctx : EvalContext) (src : SourceRows)
    (plain : q.compound = none) (lp : q.limitParameter = none) (op : q.offsetParameter = none)
    (safe : (q.settledRun ctx src.rows).fault = .none)
    {rows : List (List Value)}
    (ok : q.productionOver ctx src true = some ⟨rows, none⟩) :
    rows = q.results ctx src.rows := by
  rw [q.productionOver_rows ctx src safe ok]
  simp only [settledRun]
  split <;> simp only [Query.run, plain, Query.bindWindow_literal _ _ lp op]

/-- For every query without ordering, offset or limit, the arrangements
of its possible rankings are exactly the permutations of its sample.
For example, equal rows retain their multiplicities. An ordered or sliced
query imposes no obligation.
Proof sketch: the possible ranking is a single canonical bag. Removing
canonicalization preserves arrangements, which are exactly permutations. -/
theorem Query.unordered_arrangements (q : Query) (ctx : EvalContext) (rows output : List (List Value))
    (unordered : q.orderBy = []) (skip : q.offset = 0) (whole : q.limit = none) :
    (∃ rank ∈ q.possibleResults ctx rows, rank.arrange output) ↔
      output.Perm (q.results ctx rows) := by
  simp only [Query.possibleResults_unordered ctx unordered skip whole, List.mem_singleton,
    exists_eq_left, Ranked.arrange_canon, Ranked.arrange_singleton, Bag.arrange_iff, Bag.ofList_eq_iff]

/-- For every context, database and nonaggregate block with no compound,
ordering, window slicing or window parameters, assume the source exists,
is listable, and yields a successful, fault-free sample. Then
{name}`Query.copyAttempts` either lists precisely the permutations of
the sample as complete productions, or returns the sample followed by
an explicit gap. For example, an exhausted enumeration budget can yield
the latter. This concerns CTAS. A different consumer or failed premise
gives no guarantee.
Proof sketch: select the ordinary window branch and bind the unchanged
window. Without ordering the total-order shortcut is disabled. A fitting
listing contains every arrangement despite the sampling preference.
Otherwise the producer retains the successful sample and the gap. -/
theorem Query.copyAttempts_unordered (q : Query) (ctx : EvalContext) (db : Database)
    {src : SourceRows} {rows : List (List Value)}
    (source : q.source ctx db = some src) (simple : q.aggregate = false)
    (plain : q.compound = none) (unordered : q.orderBy = [])
    (skip : q.offset = 0) (whole : q.limit = none)
    (lp : q.limitParameter = none) (op : q.offsetParameter = none)
    (listable : q.listableOn ctx src.rows = true)
    (safe : (q.settledRun ctx src.rows).fault = .none)
    (ok : q.productionOver ctx src true = some ⟨rows, none⟩) :
    (∃ orders : List (List (List Value)),
      q.copyAttempts ctx db = some (orders.map fun rs => some ⟨rs, none⟩) ∧
        ∀ rs, rs ∈ orders ↔ rs.Perm rows) ∨
    q.copyAttempts ctx db = some [some ⟨rows, none⟩, none] := by
  have sample := q.copy_sample_rows ctx src plain lp op safe ok
  have ties : q.totallyOrdered ctx src.rows = false := by simp [totallyOrdered, unordered]
  have bound := q.bindWindow_literal ctx.parameters lp op
  cases fits : visibleOrdersFit expressionListingBudget q.offset q.limit (q.tieGroupRows ctx src.rows) with
  | false =>
    right
    simp [whole] at fits
    simp [copyAttempts, source, simple, plain, listable, safe, ok, windowProductions,
      bound, ties, whole, fits, guard, failure]
  | true =>
    left
    refine ⟨q.preferredOrders ctx src.rows, ?_, ?_⟩
    · simp [whole] at fits
      simp [copyAttempts, source, simple, plain, listable, safe, ok, windowProductions,
        bound, ties, whole, fits, guard, Function.comp_def]
    · intro rs
      rw [mem_preferredOrders, mem_visibleOrders, sample]
      exact q.unordered_arrangements ctx src.rows rs unordered skip whole

end Belay.Sqlite.Model.Resolved
