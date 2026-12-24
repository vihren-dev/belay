module

public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.JoinUsing
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.SourceExpansion
public import Belay.Sqlite.Model.Resolution.Select.Sources
public import Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import Lean.Meta.Tactic.Simp.RegisterCommand -- shake: keep (compile-time simp dependencies)
import all Belay.Sqlite.Model.Resolution.Scope.Context
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.JoinUsing
import all Belay.Sqlite.Model.Resolution.Select.Operands
import all Belay.Sqlite.Model.Resolution.Select.SourceExpansion
import all Belay.Sqlite.Model.Resolution.Select.Sources
import all Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions

public section

set_option doc.verso true

/-! The equations of the resolution of pending sources in the shape that the functions had before the
name trace was threaded through them: proofs about {lit}`FROM` clauses unfold them with
{lit}`simp only [traced_arms]` and meet the same steps as before. -/

namespace Belay.Sqlite.Model

/-- A local query keeps the single-catalog resolution path for any copies.
Proof sketch: the default environment has no family, so this reduces directly. -/
@[traced_drop] theorem CommonTableCopies.environment_local (copies : CommonTableCopies) :
    copies.environment {} = {} := by rfl

/-- For every scope and join position: a join without a condition resolves to no condition. Proof
sketch: both sides are equal by definition. -/
@[traced_arms] theorem resolveJoinCondition_none (dqs : Bool) (scope : Scope) (index : Nat) :
    resolveJoinCondition dqs scope index .none = .ok none := by rfl

/-- A merged condition resolves to itself. -/
@[traced_arms] theorem resolveJoinCondition_merged (dqs : Bool) (scope : Scope) (index : Nat)
    (condition : Resolved.Expr) : resolveJoinCondition dqs scope index (.merged condition) = .ok (some condition) := by rfl

/-- For every written condition: it resolves over the whole scope, and must then read only the sources
up to its own. Proof sketch: unfold the traced form and push the projection through the monad. -/
@[traced_arms] theorem resolveJoinCondition_written (dqs : Bool) (scope : Scope) (index : Nat) (path : List Nat)
    (term : Syntax.Expr) : resolveJoinCondition dqs scope index (.written path term) = (do
    let resolved ← condition path (resolveOperand dqs scope {} true term)
    let bound := scope.cellsBefore (index + 1)
    if resolved.readsBelow bound then pure (some resolved)
    else throw (.restriction path .laterTableInOn)) := by
  simp only [resolveJoinCondition, resolveJoinConditionTraced, resolveOperand, traced_drop]

/-- For every list of pending sources: the {lit}`ON` conditions resolve first, then the sources with
the arguments of each {lit}`json_each`. Proof sketch: unfold the traced form, push the projection
through the monad, and split on the item of each source. -/
@[traced_arms] theorem resolvePendingSources_arm (dqs : Bool) (scope : Scope) (sources : List PendingSource) :
    resolvePendingSources dqs scope sources = (do
    let conditions ← resolveAll (fun index (source : PendingSource) =>
      resolveJoinCondition dqs scope index source.condition) sources
    resolveAll (fun index ((source : PendingSource), condition) => do
      let resolved ← match source.item with
        | .table position => pure (Resolved.Source.table position)
        | .initialTable position => pure (Resolved.Source.initialTable position)
        | .each path arguments => resolveEachArguments dqs scope index path arguments
        | .pragma rows => pure (Resolved.Source.pragma rows)
        | .subquery index width => pure (Resolved.Source.subquery index width)
      pure { kind := source.kind, source := resolved, condition }) (sources.zip conditions)) := by
  simp only [resolvePendingSources, resolvePendingSourcesTraced, resolveJoinCondition, traced_drop]
  congr 1
  funext conditions
  congr 1
  funext index pair
  obtain ⟨source, condition⟩ := pair
  cases source.item <;> simp only [traced_drop, resolveEachArguments]

/-! A traced source stage preserves the result of the write. -/

/-- For every stage and continuation: the projection of a source stage is the choice on the projection
of the stage, as the write resolvers had it before the trace. Proof sketch: split on the result of the
stage; both sides are equal by definition. -/
@[traced_drop] theorem Traced.drop_sourceStage (catalog : Catalog) (step : Traced SourceIssue α)
    (next : α → TracedResolution) :
    (Traced.sourceStage catalog step next).drop = match step.drop with
      | .error (.noSuchTable name) => prepareError catalog (.noSuchTable name)
      | .error (.value issue) => issueResolution catalog [] issue
      | .ok value => (next value).drop := by
  unfold Traced.sourceStage
  cases step.drop with
  | ok _ => rfl
  | error issue => cases issue <;> rfl

/-! A SELECT without FROM or joins has no sources. -/

/-- A {lit}`SELECT` without {lit}`FROM` and without joins resolves to no source and no scope, for
any catalog. Proof sketch: unfold the resolver; there is no table to look up. -/
theorem resolveSources_none (catalog : Catalog) :
    resolveSources catalog none [] = .ok ([], []) := by
  simp [resolveSources, resolveSourcesTraced, traced_drop]

/-! The name trace preserves the result of checking a USING clause. -/

/-- For every path and position of the joined source: they change only the trace of a name of
{lit}`USING`, not its result. Proof sketch: unfold both sides; they split on the same conditions and
the records leave the result unchanged. -/
@[traced_drop] theorem drop_usingNameCheckedTraced (coalesced : Bool) (left : Scope) (right : ScopeSource)
    (name : Identifier) (path : List Nat) (rightIndex : Nat) :
    (usingNameCheckedTraced coalesced left right name path rightIndex).drop = usingNameChecked coalesced left right name := by
  simp only [usingNameChecked, usingNameCheckedTraced, traced_drop]

/-! Changing the source position changes the trace alone. -/

/-- For every position of the source in its {lit}`FROM`: the position changes only the trace of a table
lookup, not its result. Proof sketch: split on the cases of the lookup; the position is in the records only. -/
@[traced_drop] theorem drop_resolveTableReferenceTraced_index (catalog : Catalog) (path : List Nat)
    (reference : Syntax.TableReference) (index : Nat) (role : SourceKind) :
    (resolveTableReferenceTraced catalog path reference index role).drop =
      (resolveTableReferenceTraced catalog path reference 0 role).drop := by
  unfold resolveTableReferenceTraced
  split <;> rfl

/-! The trace records which name the reference resolver chose. -/

/-- For every position of the source in its {lit}`FROM`: the position changes only the trace of a table
reference, not its result. Proof sketch: the position appears only in the records of the table. -/
@[traced_drop] theorem drop_resolveReferenceTraced (catalog : Catalog) (path : List Nat)
    (reference : Syntax.TableReference)
    (queries : Nat → Except SourceIssue ScopeSource) (prefix_ : List Nat) (initial : Option Catalog) (index : Nat) :
    (resolveReferenceTraced catalog path reference queries prefix_ initial index).drop =
      resolveReference catalog path reference queries prefix_ initial := by
  unfold resolveReference resolveReferenceTraced
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals simp [traced_drop, drop_resolveTableReferenceTraced_index]

/-! The equation of {lit}`resolveSources` in the shape that the function had before the name trace was
threaded through it: proofs about the sources of {lit}`FROM` unfold it with {lit}`simp only [traced_arms]`
and meet the same steps as before. -/

/-- For every catalog, first source and joins: the sources of {lit}`FROM` resolve the first reference,
then the reference of each join in order with its check for {lit}`json_each`, then the joins in
order; more than {name}`maximumJoinTables` tables is SQLite's {lit}`at most 64 tables in a join`. Proof
sketch: unfold the traced form and push the projection through the monad. -/
@[traced_arms] theorem resolveSources_some (catalog : Catalog) (source : Syntax.TableReference)
    (joins : List Syntax.Join) (start : Nat)
    (queries : Nat → Except SourceIssue ScopeSource) (prefix_ : List Nat) (initial : Option Catalog) :
    resolveSources catalog (some source) joins start queries prefix_ initial = (do
      if joins.length + 1 > maximumJoinTables then throw (.value (.prepare .tooManyTables))
      let (firstItem, firstSource) ← resolveReference catalog [1] source queries prefix_ initial
      let operators := joins.map (joinOperator ·.operator)
      let joined ← resolveAll (fun item ((join : Syntax.Join), operator) => do
        let resolved ← resolveReference catalog [2, item, 1] join.source queries prefix_ initial
        let earlier := source :: (joins.take item).map (·.source)
        (functionJoinChecked (earlier.any (·.arguments.isSome)) item join operator).mapError
          (SourceIssue.value ∘ ValueIssue.under prefix_)
        pure resolved) (joins.zip operators)
      let placed := Scope.place (firstSource :: joined.map Prod.snd) start
      let (scope, conditions) ← (mergeJoins (operators.any rightOrFull) (placed.take 1) 0
        (joins.zip (operators.zip (placed.drop 1)))).mapError (SourceIssue.value ∘ ValueIssue.under prefix_)
      let first : PendingSource := { item := firstItem, kind := .inner, condition := .none }
      pure (first :: ((joined.map Prod.fst).zip conditions).map fun (item, kind, condition) => { item, kind, condition },
        scope)) := by
  simp only [resolveSources, resolveSourcesTraced, placeSourcesTraced, mergeJoins, traced_drop]

/-- For every input: the projection of the traced sources of {lit}`FROM` is {name}`resolveSources`. A proof
that meets the projection inside a traced resolver rewrites it with this equation, then with
{name}`resolveSources_some`. Proof sketch: both sides are equal by definition. -/
theorem resolveSourcesTraced_drop (catalog : Catalog) (source : Option Syntax.TableReference)
    (joins : List Syntax.Join) (start : Nat)
    (queries : Nat → Except SourceIssue ScopeSource) (prefix_ : List Nat) (initial : Option Catalog) :
    (resolveSourcesTraced catalog source joins start queries prefix_ initial).drop =
      resolveSources catalog source joins start queries prefix_ initial := by rfl

/-! The identity re-indexing of written syntax (ADR 0017, S6). Resolving a write copies its expressions
with {lit}`Syntax.Expr.reindex` and the identity function, so a law about a written expression can
state its premises about the expression itself. -/

namespace Syntax

mutual
/-- For every expression, changing every query index with the identity function keeps the expression.
Proof sketch: induction over the mutual expression and list types; each constructor rebuilds its
parts from themselves, and the index functions give the same indexes. -/
theorem Expr.reindex_id_aux : ∀ expression : Expr, Id.run (expression.reindexM (pure : Nat → Id Nat)) = expression
  | .negate operand => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .positive operand => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .compare operator left right => by simp [Expr.reindexM, Expr.reindex_id_aux left, Expr.reindex_id_aux right]
  | .and left right => by simp [Expr.reindexM, Expr.reindex_id_aux left, Expr.reindex_id_aux right]
  | .or left right => by simp [Expr.reindexM, Expr.reindex_id_aux left, Expr.reindex_id_aux right]
  | .not operand => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .isNull operand negated => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .call name arguments => by simp [Expr.reindexM, Expr.reindexList_id_aux arguments]
  | .arithmetic operator left right => by simp [Expr.reindexM, Expr.reindex_id_aux left, Expr.reindex_id_aux right]
  | .cast operand typeName => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .collate operand name => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .exists child => by simp [Expr.reindexM]
  | .inQuery operand child negated => by simp [Expr.reindexM, Expr.reindex_id_aux operand]
  | .subquery child => by simp [Expr.reindexM]
  | .inList operand values negated => by
    simp [Expr.reindexM, Expr.reindex_id_aux operand, Expr.reindexList_id_aux values]
  | .between operand low high negated => by
    simp [Expr.reindexM, Expr.reindex_id_aux operand, Expr.reindex_id_aux low, Expr.reindex_id_aux high]
  | .caseOf operands hasBase => by simp [Expr.reindexM, Expr.reindexList_id_aux operands]
  | .concatenate left right => by simp [Expr.reindexM, Expr.reindex_id_aux left, Expr.reindex_id_aux right]
  | .raise kind (some message) => by simp [Expr.reindexM, Expr.reindex_id_aux message]
  | .null => rfl
  | .numeric text => rfl
  | .string bytes => rfl
  | .blob bytes => rfl
  | .parameter number => rfl
  | .currentTime keyword => rfl
  | .identifier name quote => rfl
  | .qualified source column schema => rfl
  | .callStar name => rfl
  | .raise kind none => rfl

/-- For every list of expressions, changing every query index with the identity function keeps the list.
Proof sketch: induction on the list with {name}`Expr.reindex_id_aux`. -/
theorem Expr.reindexList_id_aux : ∀ expressions : List Expr,
    Id.run (Expr.reindexListM (pure : Nat → Id Nat) expressions) = expressions
  | [] => rfl
  | first :: rest => by simp [Expr.reindexListM, Expr.reindex_id_aux first, Expr.reindexList_id_aux rest]
end

/-- For every written expression, {name}`Expr.reindex` with the identity function is the expression.
In plain words, copying syntax without changing the query indexes changes nothing. Proof sketch:
{name}`Expr.reindex_id_aux`. -/
theorem Expr.reindex_id (expression : Expr) : expression.reindex id = expression :=
  by simpa [Expr.reindex, Function.comp_def] using Expr.reindex_id_aux expression

end Syntax

/-! Ordinary source resolution cannot succeed for an unexpanded stored view. These
facts retain the identity preparation path of existing query-resolution laws. -/

/-- A successfully resolved reference without an indexed query or function
arguments does not find a stored view. Proof sketch: a physical table excludes a view in the shared
namespace; every remaining unexpanded view branch reports an issue. -/
theorem resolveReference_noView (catalog : Catalog) (path : List Nat)
    (reference : Syntax.TableReference) (queries : Nat → Except SourceIssue ScopeSource)
    (prefix_ : List Nat) (resolved : SourceItem × ScopeSource)
    (ok : resolveReference catalog path reference queries prefix_ = .ok resolved) :
    reference.namesStoredView catalog none = false := by
  unfold Syntax.TableReference.namesStoredView
  cases named : reference.query with
  | some index => simp
  | none =>
    cases schema : reference.schema with
    | some name => simp
    | none =>
      show (true && reference.arguments.isNone && (catalog.findView reference.table).isSome) = false
      cases table : catalog.findTable reference.table with
      | some found =>
        obtain ⟨position, shape⟩ := found
        simp [Catalog.findView_none_of_table table]
      | none =>
        cases view : catalog.findView reference.table with
        | none => simp
        | some found =>
          cases arguments : reference.arguments with
          | some => simp
          | none =>
            simp [resolveReference, resolveReferenceTraced, named, schema, arguments, resolveTableReferenceTraced, table, view,
              refuseTable, traced_drop, Except.mapError, SourceIssue.under] at ok

/-- If all FROM references resolve, none of its named sources without arguments
is an unexpanded stored view. No FROM has no references, as in {name}`resolveSources`.
Proof sketch: successful source resolution gives a successful first reference and
one successful resolution per join; apply {name}`resolveReference_noView` to each. -/
theorem resolveSources_noView (catalog : Catalog) (source : Option Syntax.TableReference)
    (joins : List Syntax.Join) (start : Nat) (queries : Nat → Except SourceIssue ScopeSource)
    (prefix_ : List Nat) (pending : List PendingSource) (scope : Scope)
    (ok : resolveSources catalog source joins start queries prefix_ = .ok (pending, scope)) :
    (source.any fun first => (first :: joins.map (·.source)).any (·.namesStoredView catalog none)) = false := by
  cases source with
  | none => rfl
  | some source =>
    simp only [resolveSources_some, bind, Except.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i first firstOk
    split at ok <;> try contradiction
    rename_i joined joinedOk
    have firstNoView := resolveReference_noView catalog [1] source queries prefix_ first firstOk
    have joinNoView : ∀ join ∈ joins, join.source.namesStoredView catalog none = false := by
      intro join member
      obtain ⟨index, atIndex⟩ := List.getElem?_of_mem member
      have pairAt : (joins.zip (joins.map (joinOperator ·.operator)))[index]? =
          some (join, joinOperator join.operator) := by simp [List.getElem?_zip_eq_some, atIndex]
      obtain ⟨value, _, step⟩ := (resolveAllFrom_ok _ 0 _ joined joinedOk).2 index _ pairAt
      simp only [Nat.zero_add] at step
      split at step <;> try contradiction
      rename_i resolved referenceOk
      exact resolveReference_noView catalog [2, index, 1] join.source queries prefix_ resolved referenceOk
    simpa [firstNoView, List.any_map, List.any_eq_false] using joinNoView

/-- A query whose ordinary sources resolve needs no view copies. With no written
subqueries it also has no WITH definitions, so preparation keeps its query intact.
Proof sketch: {name}`resolveSources_noView` removes the only possible expansion trigger. -/
theorem querySourceCopiesNeeded_nil (catalog : Catalog) (query : Syntax.Subquery)
    (pending : List PendingSource) (scope : Scope)
    (ok : resolveSources catalog query.source query.joins = .ok (pending, scope)) :
    querySourceCopiesNeeded catalog query [] = false := by
  simpa [querySourceCopiesNeeded] using
    resolveSources_noView catalog query.source query.joins 0 _ [] pending scope ok

end Belay.Sqlite.Model
