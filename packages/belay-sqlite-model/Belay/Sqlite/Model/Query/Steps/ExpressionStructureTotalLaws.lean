module

import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindowLaws
import all Belay.Sqlite.Model.Query.Eval.SubqueryContext
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.ExpressionGuardLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Calm.OverflowOutcomeLaws
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.BlockCertificateValidityLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Existence of checked structural runs for expression bodies. -/

namespace Belay.Sqlite.Model.Resolved

/-- A safe block with a bound window and no sources succeeds on any faultless seed.
The safety law fixes the ending for each valid group arrangement. -/
private theorem seed_done (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (c : BlockCertificate) (seed : SourceRows) (quiet : seed.fault = .none)
    (simple : q.compound = none) (empty : q.sources = [])
    (bound : q.bindWindow ctx.parameters = some q) (safe : q.safeOnAnyRows) :
    RunEnd.done.Guarantees (q.runBlockOccurrences ctx db initial seed c fun _ => []) := by
  simp only [Query.runBlockOccurrences, Query.skipsDerived, empty, List.any_nil, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, bound, Option.isNone_some, Query.joinOccurrences,
    bind, Option.bind, pure, Pure.pure, RunEnd.Guarantees, Option.some.injEq, exists_eq_left',
    List.all_nil, Bool.true_and, Option.isSome_some]
  intro valid
  exact ⟨q.blockEnding_of_safe ctx q seed c simple bound safe quiet
    (BlockCertificate.arrangesGroups_of_valid ((BlockCertificate.valid_iff ..).mp valid)), by simp⟩

/-- If {name}`Occurrences.totalStructure` passes, each result of the forest run exists.
On a valid result the ending is successful and the ranking is present. This holds for
every context, database pair, certificate, enclosing row and optional context stack.
Induct over the forest. A child at exhausted depth supplies a successful empty result.
Apply the single-source and compound ending laws to the child guarantees. -/
theorem Occurrences.totalStructure_guarantees (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (c : t.Cert) (outer : Option (List Value))
    (below : Option (List EvalContext)) (ok : t.totalStructure) :
    ∀ o ∈ t.run ctx db initial c outer below, RunEnd.done.Guarantees o := by
  induction t generalizing ctx outer below with
  | nil => simp [run]
  | cons q cs ss children siblings =>
    simp only [totalStructure, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨lim, off⟩, shape⟩, sub⟩, rest⟩ := ok
    have binds := Query.bindWindow_literal ctx.parameters q lim off
    let cells := outer.elim [] (outerCells q.outer)
    let inputs := match below with
      | none => cs.run ctx db initial c.2.1 (some cells)
      | some [] => cs.queries.map fun _ => some ({} : NestedResult)
      | some (next :: tail) => cs.run next db initial c.2.1 (some cells) (some tail)
    have count : inputs.length = cs.queries.length := by
      cases below with
      | none => exact run_length ..
      | some ls => cases ls <;> simp [inputs, run_length, *]
    have done_ : ∀ o ∈ inputs, RunEnd.done.Guarantees o := by
      cases below with
      | none => exact children _ _ _ _ sub
      | some ls =>
        cases ls with
        | nil => simp [inputs, RunEnd.Guarantees]
        | cons => exact children _ _ _ _ sub
    intro o member
    rcases List.mem_cons.mp member with rfl | later
    · simp only [run] at *
      split
      · rename_i simple
        simp only [simple, Bool.and_eq_true, Bool.not_eq_true'] at shape
        obtain ⟨⟨⟨safe, plain⟩, deciding⟩, sources⟩ := shape
        have flag (seed : SourceRows) (uses) :
            q.runBlockOccurrences ctx db initial seed c.1.1 uses below.isSome =
              q.runBlockOccurrences ctx db initial seed c.1.1 uses := by
          cases below <;> first | rfl | exact q.runBlockOccurrences_of_plain plain deciding ..
        rw [flag]
        change RunEnd.done.Guarantees (q.runBlockOccurrences ctx db initial _ c.1.1
          fun _ => cs.queries.zip inputs)
        split at sources
        · rename_i empty kids
          simp only [kids, List.zip_nil_left]
          exact seed_done ctx db initial q _ _ rfl simple empty binds safe
        · rename_i kind i width cond child from_ kids
          cases ins : inputs with
          | nil => simp [kids, ins] at count
          | cons first tail =>
            have len := count
            simp [ins, kids] at len
            subst tail
            simp only [kids, List.zip_cons_cons, List.zip_nil_left]
            cases skip : q.skipsDerived ctx with
            | true => simp [Query.runBlockOccurrences, skip, RunEnd.Guarantees]
            | false =>
              apply q.singleSource_guarantees ctx db initial child _ _ from_ simple rfl skip
                (by simp [binds]) (done_ first (by simp [ins]))
              simp [Query.singleSourceEnding, binds, safe]
        · contradiction
      · rename_i cmp compound
        simp only [compound, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at shape
        change RunEnd.done.Guarantees (cmp.runOccurrences ctx q cells inputs _ _ below.isSome)
        have flag (block choices) : cmp.runOccurrences ctx q cells inputs block choices
            below.isSome = cmp.runOccurrences ctx q cells inputs block choices := by
          cases below with
          | none => rfl
          | some => exact cmp.runOccurrences_of_plain _ _ _ _ _ _ (by simp [shape.1])
        rw [flag]
        exact cmp.guarantees_done _ _ _ _ _ _ (count.trans shape.2) (by simp [binds]) done_
    · exact siblings _ _ _ _ rest _ later

end Belay.Sqlite.Model.Resolved
