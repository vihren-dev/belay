module

public import Belay.Sqlite.Model.Execution.Dispatch.FiniteProductLaws

public import Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.RowSearch
import all Belay.Sqlite.Model.Execution.Dispatch.FiniteTransfer

public section

set_option doc.verso true

/-! A grouped INSERT SELECT retains earlier choices without a rename. -/

namespace Belay.Sqlite.Model

/-- For any partial identity on elements, a successful traversal
preserves the list. Proof sketch: each returned head equals the input
head. Apply the induction hypothesis to the successful tail. -/
private theorem mapM_preserved {α : Type} {f : α → Option α} {xs ys : List α}
    (ok : xs.mapM f = some ys) (fixed : ∀ x y, f x = some y → y = x) : ys = xs := by
  induction xs generalizing ys with
  | nil => exact (Option.some.inj ok).symm
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f x with
    | none => simp [head] at ok
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [head, tail] at ok
      | some zs => simpa [head, tail, fixed _ _ head, ih tail] using ok.symm

/-- For any systems and original catalog, moving a finite component
without a rename using {name}`moveFinite` keeps that component on
success. Failure gives no guarantee. Proof sketch: the change keeps its
name and both row lists. Lift that identity through both traversals. -/
theorem SqliteComponent.moveFinite_noRename {s t : SqliteSystem} {db : Catalog}
    {x y : SqliteComponent} (ok : moveFinite s t db none x = some y) : y = x := by
  cases x with
  | permutation => contradiction
  | alternatives choices =>
    simp only [moveFinite, bind, Option.bind] at ok
    split at ok
    · contradiction
    · rename_i result success
      have fixed := mapM_preserved success (by
        intro a b mapped
        apply mapM_preserved mapped
        intro u v kept
        split at kept
        · contradiction
        · split at kept
          · contradiction
          · exact (Option.some.inj kept).symm)
      subst result
      exact (Option.some.inj ok).symm

/-- For all systems, catalogs and component lists, a successful check of
each old component by {name}`SqliteComponent.moveFinite` without a rename
preserves their order and content. An empty input yields an empty list.
A failed traversal gives no guarantee.
Proof sketch: lift the single component identity over the list. -/
theorem SqliteComponent.mapM_moveFinite_noRename {s t : SqliteSystem} {db : Catalog}
    {old keep : List SqliteComponent}
    (ok : old.mapM (moveFinite s t db none) = some keep) : keep = old :=
  mapM_preserved ok fun _ _ h => moveFinite_noRename h

/-- Suppose the system stores exactly one handle at the given id. The
active handle returned by {name}`SqliteSystem.activeProgram` has no prepared
statements, no snapshot and unlocked access. Assume a plain MAIN
INSERT SELECT without conflict clauses, RETURNING, an explicit algorithm or
nested queries. Suppose the plan skips global checks, old locations resolve
to live MAIN on that connection or its file, and the independence check
selects the target.
Suppose the recorded call succeeds with a change count and no gaps,
every original component moves without a rename, and the returned
executions group successfully. For every budget, {name}`RowCandidate.search`
then returns exactly one reply with that count, the primary successor
and the added components followed by all original components. It reports
no gap, one evaluation, no probes and no resolutions. This gives no
conclusion if any check fails.

Proof sketch: successful movement preserves each original component.
Reduce the grouping branch with the recorded result and both successful
traversals. The dispatcher takes this branch before fallback. -/
theorem RowCandidate.search_grouped_insert (c : RowCandidate)
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {pos cells q rules locs target n next rest keep added}
    (active : c.system.activeProgram id key ctx sql = some (h, p))
    (insert : (p.livePlan h).statement = .insertSelect pos cells q [] [] none [] rules)
    {original : SqliteHandle} (single : c.system.handles = [(id, original)])
    (idle : h.statements.isEmpty = true ∧ h.session.state.snapshot.isNone = true ∧
      h.access = .unlocked)
    (main : (p.livePlan h).slot = .main) (localOnly : (p.livePlan h).checkAll = false)
    (held : c.components.mapM SqliteComponent.finiteLocations = some locs)
    (allowed : locs.flatten.all (fun loc => match loc.image with
      | .live who slot => who == id && slot == .main
      | .file path => h.file == some path
      | .saved .. => false) = true)
    (independent : (p.livePlan h).independentInsert id h c.system locs.flatten = some target)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (ran : c.system.recordedCall id key ctx clock index sql params =
      (.continued (.done n) next rest, []))
    (moved : c.components.mapM
      (SqliteComponent.moveFinite c.system next h.session.state.database.main.catalog none) = some keep)
    (grouped : SystemExecution.groupLayouts ⟨.done n, next⟩ rest target = some added) :
    c.search id key ctx clock index sql params budget =
      ⟨[(.done n, ⟨next, added ++ c.components⟩)], none, { evaluations := 1 }⟩ := by
  obtain rfl := SqliteComponent.mapM_moveFinite_noRename moved
  have branch : finiteStep c id h (p.livePlan h) budget
      (fun s => s.recordedCall id key ctx clock index sql params) =
      some ⟨[(.done n, ⟨next, added ++ c.components⟩)], none, { evaluations := 1 }⟩ := by
    simp at allowed
    simp [guard, finiteStep, single, idle.1, idle.2.1, idle.2.2, main, localOnly, held,
      insert, independent, ran, moved, grouped]
    split
    · rfl
    · rename_i blocked
      exact (blocked allowed).elim
  simp [search, active, insert, branch]

open LayoutAssignment

/-- Under the same dispatch checks as {name}`RowCandidate.search_grouped_insert`,
assume stable storage and valid products before and after grouping. For
every realized prior choice, assume a pair occurs after installation
if and only if a witness execution has that output and its successor
becomes the target after installation. Then for every budget, output
and target system, {name}`RowCandidate.search` satisfies
{name}`RowSearch.Represents` exactly when some concrete system in
{name}`RowCandidate.representation` yields that pair in the reported call.
The claim excludes fallback, failed guards and invalid products.

Proof sketch: reduce dispatch to its single grouped reply and split
the resulting product with {name}`RowCandidate.group_exact`. -/
theorem RowCandidate.search_grouped_insert_exact (c : RowCandidate)
    {id : Int} {key : Option Int} {ctx : ResolveContext} {sql : Syntax.Statement}
    {h : SqliteHandle} {p : PreparedSql} {pos cells q rules locs target n next rest keep added}
    (active : c.system.activeProgram id key ctx sql = some (h, p))
    (insert : (p.livePlan h).statement = .insertSelect pos cells q [] [] none [] rules)
    {original : SqliteHandle} (single : c.system.handles = [(id, original)])
    (idle : h.statements.isEmpty = true ∧ h.session.state.snapshot.isNone = true ∧
      h.access = .unlocked)
    (main : (p.livePlan h).slot = .main) (localOnly : (p.livePlan h).checkAll = false)
    (held : c.components.mapM SqliteComponent.finiteLocations = some locs)
    (allowed : locs.flatten.all (fun loc => match loc.image with
      | .live who slot => who == id && slot == .main
      | .file path => h.file == some path
      | .saved .. => false) = true)
    (independent : (p.livePlan h).independentInsert id h c.system locs.flatten = some target)
    (clock : Option Clock) (index : Nat) (params : List Value) (budget : Nat)
    (ran : c.system.recordedCall id key ctx clock index sql params =
      (.continued (.done n) next rest, []))
    (moved : c.components.mapM
      (SqliteComponent.moveFinite c.system next h.session.state.database.main.catalog none) = some keep)
    (grouped : SystemExecution.groupLayouts ⟨.done n, next⟩ rest target = some added)
    (before : WellFormed c.components c.system) (initial : c.system.StableStorage)
    (wf : WellFormed (added ++ c.components) next) (stable : next.StableStorage)
    (transfer : ∀ a, Realizes c.components a → ∀ y, y ∈ SystemStep.reported
      ((install (lookup a) c.system).recordedCall id key ctx clock index sql params) ↔
      ∃ z ∈ SystemExecution.mk (.done n) next :: rest, z.output = y.output ∧
        install (lookup a) z.next = y.next)
    (answer : Output) (targetSystem : SqliteSystem) :
    (c.search id key ctx clock index sql params budget).Represents answer targetSystem ↔
      ∃ u, representation.γ c u ∧ SystemExecution.mk answer targetSystem ∈
        SystemStep.reported (u.recordedCall id key ctx clock index sql params) := by
  rw [search_grouped_insert c active insert single idle main localOnly held allowed independent
    clock index params budget ran moved grouped]
  exact group_exact (x := ⟨.done n, next⟩) active ran grouped before initial wf stable transfer
    answer targetSystem

end Belay.Sqlite.Model
