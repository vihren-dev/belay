module

public import Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy
public import Belay.Sqlite.Model.Query
import all Belay.Sqlite.Model.Execution.Dispatch.DelayedCopy

public section

set_option doc.verso true

/-! Connect symbolic unordered copies to the ordinary CTAS producer,
including when its explicit representation runs out of budget. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every query, context, frame and successful {name}`Query.freeCopy`
sample, all three conclusions hold.

* The sample has no failure.
* The ordinary source exists. For every output, an arrangement of a
  {name}`Query.possibleResults` ranking gives that output exactly when
  it permutes the sample rows, including repeated occurrences.
* The ordinary {name}`Query.copyAttempts` either lists precisely those
  permutations with no failure or retains the sample and an explicit gap.

For example, even when the ordinary listing leaves a gap the ranking
still determines the entire set of legal orders. A refused sample
implies nothing. The claim concerns CTAS before storage conversion.
Proof sketch: recover the guarded source, literal window and successful
production. Identify the sample with the ordinary result and apply
the unordered ranking and CTAS listing laws separately. -/
theorem Query.freeCopy_exact (q : Query) (ctx : EvalContext) (frame : Database)
    {sample : SourceProduction} (hit : q.freeCopy ctx frame = some sample) :
    sample.failure = none ∧
    (∃ src, q.source ctx frame = some src ∧ ∀ output,
      (∃ rank ∈ q.possibleResults ctx src.rows, rank.arrange output) ↔ output.Perm sample.rows) ∧
    ((∃ orders : List (List (List Value)),
      q.copyAttempts ctx frame = some (orders.map fun rs => some ⟨rs, none⟩) ∧
        ∀ rs, rs ∈ orders ↔ rs.Perm sample.rows) ∨
      q.copyAttempts ctx frame = some [some sample, none]) := by
  simp [freeCopy, guard, Option.bind_eq_some_iff] at hit
  obtain ⟨⟨simple, plain, unordered, whole, skip, lp, op, _⟩,
    src, source, ⟨listable, safe⟩, production, ok⟩ := hit
  rcases sample with ⟨rows, failure⟩
  change failure = none at ok
  subst failure
  refine ⟨rfl, ⟨src, source, ?_⟩, q.copyAttempts_unordered ctx frame source simple
    plain unordered skip whole lp op listable safe production⟩
  intro output
  have result := q.copy_sample_rows ctx src plain lp op safe production
  simpa only [result] using q.unordered_arrangements ctx src.rows output unordered skip whole

/-- For every successful free copy, the deduplicated CTAS attempts
either contain exactly all successful permutations of its sample,
or consist of the sample and a gap. For example, duplicate rows cannot
produce extra failure alternatives. A refused copy gives no guarantee.
Proof sketch: deduplication preserves membership. Each successful
entry identifies its complete row list, while the two entries of the
incomplete listing are distinct. -/
theorem Query.freeCopy_attempts (q : Query) (ctx : EvalContext) (frame : Database)
    {sample : SourceProduction} (hit : q.freeCopy ctx frame = some sample) :
    ∃ attempts, (q.copyAttempts ctx frame).map List.eraseDups = some attempts ∧
      ((∀ x, x ∈ attempts ↔ ∃ rows, rows.Perm sample.rows ∧ x = some ⟨rows, none⟩) ∨
       attempts = [some sample, none]) := by
  rcases (q.freeCopy_exact ctx frame hit).2.2 with ⟨orders, listing, perms⟩ | gap
  · rw [listing]
    refine ⟨_, rfl, .inl ?_⟩
    intro x
    simp only [List.mem_eraseDups, List.mem_map, perms, eq_comm]
  · rw [gap]
    exact ⟨_, rfl, .inr rfl⟩

end Belay.Sqlite.Model.Resolved
