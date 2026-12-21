module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryEval
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.ExpressionEntryDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionListings
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionScalarListingLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.PossibleResults
public import Belay.Sqlite.Model.Query.Eval.QueryEval
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryResults
public import Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionListings
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws

public section

set_option doc.verso true

/-! Agreement on the listed keys preserves expression reads and scan results. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- With one descriptor at an available depth, a permitted lookup chooses one body
arrangement per normalized key and returns empty rows for every other index. Every such
assignment gives a permitted lookup. Recover
the assignment by reading the normalized cells and apply the sharing condition. -/
theorem keyed_reads {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (lower : List EvalContext) {b : ExpressionBody}
    (one : p.expansion.bodies = [b]) (height : b.height < lower.length)
    (f : Nat → List Value → SubqueryRun) :
    p.PermittedReads db initial lower f ↔ ∃ g,
      (∀ row, ∃ rank, b.meaning lower db initial (b.cells row) rank ∧
        rank.arrange (g (b.cells row))) ∧ f = keyedInput b g := by
  have mem : b ∈ p.expansion.bodies := one ▸ List.mem_cons_self
  constructor
  · intro h
    let g := fun (k : Option (List Value)) => (f b.index (k.getD [])).rows
    have value (row) : f b.index row = {rows := g (b.cells row), fault := .none} := by
      have ⟨same, allowed⟩ := h.2 b mem row
      simp only [Nat.not_le_of_lt height, ↓reduceIte] at allowed
      obtain ⟨_, rows, _, _, eq⟩ := allowed
      have copy := same ((b.cells row).getD []) (b.cells_idem row).symm
      change f b.index row = { rows := (f b.index ((b.cells row).getD [])).rows, fault := .none }
      rw [← copy, eq]
    refine ⟨g, ?_, ?_⟩
    · intro row
      have allowed := (h.2 b mem row).2
      simp only [Nat.not_le_of_lt height, ↓reduceIte] at allowed
      obtain ⟨r, rows, ok, arr, eq⟩ := allowed
      have same : g (b.cells row) = rows := congrArg SubqueryRun.rows ((value row).symm.trans eq)
      exact ⟨r, ok, same ▸ arr⟩
    · funext i row
      by_cases eq : i = b.index
      · simpa [keyedInput,eq] using value row
      · rw [h.1 i (by simpa [one] using Ne.symm eq)]
        simp [keyedInput, eq]
  · rintro ⟨g, ok, rfl⟩
    constructor
    · intro i absent row
      simp [keyedInput, Ne.symm (absent b mem)]
    · intro b' hb row
      obtain rfl := List.mem_singleton.mp (one ▸ hb)
      refine ⟨fun _ h => by simp [keyedInput,h], ?_⟩
      simp only [Nat.not_le_of_lt height, ↓reduceIte]
      obtain ⟨r, hr, arr⟩ := ok row
      exact ⟨r, _, hr, arr, by simp [keyedInput]⟩

/-- For a plain noncompound block, agreement on each source row preserves the listed
rankings. Compare the filter and the records on the rows it keeps. -/
theorem plainResults_agree (q : Query) (a b : EvalContext) (rows : List (List Value))
    (ok : ∀ row ∈ rows, a.AgreesAt b row) (simple : q.compound = none)
    (plain : q.aggregate = false) :
    q.possibleResults a rows = q.possibleResults b rows := by
  have keep : filtered a q rows = filtered b q rows := by
    apply List.filter_congr
    intro row hr
    cases q.filter <;> simp [((ok row hr).eval _).1]
  have same : records a q (filtered a q rows) = records b q (filtered b q rows) := by
    rw [← keep]
    simp only [records, plain, Bool.false_eq_true, ↓reduceIte]
    apply List.map_congr_left
    intro row h
    have here := ok row (List.mem_filter.mp h).1
    have calls (call : Aggregate) : call.eval a [row] = call.eval b [row] :=
      call.eval_agrees _ _ (by simpa using here)
    simp only [calls, fun e => (here.eval e).1]
  simp only [Query.possibleResults, Query.tieGroupRows, Query.uniqueRecords, simple, same]

/-- A successful scan size check fixes the joined source independently of the context.
No derived source is skipped. Inspect the seed and the two table origins. -/
theorem scanJoin (q : Query) (a b : EvalContext) (db : Database) (initial : Option Database)
    {size} (ok : q.scanSize db initial = some size) :
    q.skipsDerived b = false ∧
    q.joinOccurrences a db initial q.sources [] ⟨[[]],0,.none,[]⟩ =
      q.joinOccurrences b db initial q.sources [] ⟨[[]],0,.none,[]⟩ := by
  unfold Query.scanSize at ok
  split at ok <;> try contradiction
  all_goals rename_i hs
  all_goals constructor
  all_goals first | solve | simp [Query.skipsDerived, hs, Source.isSubquery] | rw [hs]; rfl

end Belay.Sqlite.Model.Resolved
