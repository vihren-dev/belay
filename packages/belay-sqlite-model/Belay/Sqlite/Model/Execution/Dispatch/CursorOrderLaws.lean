module

public import Belay.Sqlite.Model.Execution.Dispatch.ScanCursor
public import Belay.Core.Effects
import Belay.Sqlite.Model.Values
import all Belay.Sqlite.Model.Execution.Dispatch.ScanCursor
import all Belay.Sqlite.Model.Execution.Dispatch.StreamScan

public section

set_option doc.verso true

/-! Legal engine choices determine one cursor per input order. -/

namespace Belay.Sqlite.Model.ScanInput
open Belay.Core.Effects

/-- Every order request asks for a permutation of all input occurrences.
Proof sketch: project the kind supplied to {name}`RequestScope.fresh`. -/
theorem order_kind (input : ScanInput) (root : RequestScope) :
    (input.orderRequest root).kind = .permutation input.rows.length := by
  simp only [orderRequest, RequestScope.fresh_request]

/-- For every input, root and step, the order and clock IDs differ.
Proof sketch: equal paths would identify direct sites one and zero. -/
theorem order_ne_clock (input : ScanInput) (root : RequestScope) (clock : StepClock Value) :
    (input.orderRequest root).id ≠ clock.question.id := by
  obtain ⟨step, path⟩ := clock.question_site
  intro same
  have eq := congrArg RequestId.path same
  simp only [orderRequest, RequestScope.fresh_request, path, RequestScope.allocate_eq_iff] at eq
  exact Nat.one_ne_zero eq.2.1

/-- For any in-bounds indices array traversal returns the selected rows
in index order. Proof sketch: evaluate each lookup by induction. -/
private theorem indices (rows : List ResultRow) (order : List Nat)
    (bounds : ∀ i ∈ order, i < rows.length) :
    (order.mapM fun i => rows.toArray[i]?) =
      some (order.pmap (fun i (h : i < rows.length) => rows[i]) bounds) := by
  induction order with
  | nil => rfl
  | cons i tail ih =>
    rw [List.mapM_cons, ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))]
    simp [List.getElem?_eq_getElem (bounds i (by simp))]

/-- For every permutation of the input positions, {name}`arrange`
returns exactly the rows at those positions in order. Proof sketch:
permutation membership bounds every index, so all lookups succeed. -/
theorem arrange_some (input : ScanInput) (order : List Nat)
    (legal : order.Perm (List.range input.rows.length)) :
    input.arrange order = some (order.pmap (fun i (h : i < input.rows.length) => input.rows[i])
      (fun i mem => List.mem_range.mp (legal.mem_iff.mp mem))) := by
  have accept : (SqliteRequest.permutation input.rows.length).accepts order = true :=
    decide_eq_true legal
  simp only [arrange, accept, guard, ↓reduceIte]
  exact indices ..

/-- On every input an order succeeds exactly when it permutes the
indices, including the empty order for empty input. Proof sketch:
the guard rejects all others and {name}`arrange_some` handles success. -/
theorem arrange_iff (input : ScanInput) (order : List Nat) :
    (input.arrange order).isSome = true ↔ order.Perm (List.range input.rows.length) := by
  constructor
  · intro ok
    by_cases accept : (SqliteRequest.permutation input.rows.length).accepts order = true
    · exact (SqliteRequest.accepts_iff _ _).mp accept
    · simp [arrange, guard, accept] at ok; contradiction
  · intro legal
    rw [arrange_some input order legal]
    rfl

/-- Every successful arrangement preserves row multiplicities.
Proof sketch: map the index permutation through lookup. Looking up
the original range recovers the input by extensionality. -/
theorem arrange_perm (input : ScanInput) (order : List Nat) (rows : List ResultRow)
    (ok : input.arrange order = some rows) : rows.Perm input.rows := by
  have legal := (arrange_iff input order).mp (by rw [ok]; rfl)
  rw [arrange_some input order legal] at ok
  cases ok
  have identity :
      (List.range input.rows.length).pmap (fun i (h : i < input.rows.length) => input.rows[i])
        (fun _ m => List.mem_range.mp m) = input.rows := by
    apply List.ext_getElem <;> simp
  exact (legal.pmap (fun i (h : i < input.rows.length) => input.rows[i])
    (H₂ := fun _ m => List.mem_range.mp m)).trans (List.Perm.of_eq identity)

variable {S F G : Type} {Scope : Type → Type → Type 1}

/-- The cursor starts with this projection, these ordered occurrences
and a fresh step clock at the invocation root. Use this predicate
to describe an open result without exposing the cursor constructor. -/
def Starts (input : ScanInput) (root : RequestScope) (rows : List ResultRow)
    (cursor : ScanCursor) : Prop :=
  cursor = ⟨input.projection, rows, .start root⟩

/-- For every empty or singleton input and invocation root, opening
returns a fresh cursor directly. Proof sketch: the length bound rules
out the only branch containing a request. -/
theorem open_small (input : ScanInput) (root : RequestScope) (small : input.rows.length ≤ 1) :
    ∃ c, input.Starts root input.rows c ∧
      input.openCursor (S := S) (F := F) (G := G) (Scope := Scope) root = .ret (some c) := by
  refine ⟨_, rfl, ?_⟩
  unfold openCursor
  split
  · rfl
  · rfl
  · rename_i _ _ _ eq
    simp [eq] at small

/-- For any state, fault, gap and scope types, input and invocation root,
if the input has at least two rows, {name}`openCursor` calls {name}`orderRequest`
at that root with a continuation. For every permitted order, {name}`arrange`
returns some rows and the continuation returns a cursor satisfying {name}`Starts`
for those rows, input and root. The theorem requires nothing for smaller
inputs and leaves the continuation unconstrained on unpermitted replies.
Proof sketch: apply {name}`arrange_some` to the sole continuation. -/
theorem open_many (input : ScanInput) (root : RequestScope) (many : 1 < input.rows.length) :
    ∃ next : List Nat → Program (Operations SqliteRequest S F G) Scope (Option ScanCursor),
      input.openCursor root = .call (.left (input.orderRequest root)) next ∧
      ∀ order, (input.orderRequest root).kind.permits order →
        ∃ rows c, input.arrange order = some rows ∧ input.Starts root rows c ∧
          next order = .ret (some c) := by
  refine ⟨fun order => .ret ((input.arrange order).map fun rows =>
    ⟨input.projection, rows, .start root⟩), ?_, ?_⟩
  · unfold openCursor
    split <;> first | rfl | rename_i eq; simp [eq] at many
  · intro order legal
    rw [order_kind] at legal
    dsimp only
    rw [arrange_some input order legal]
    exact ⟨_, _, rfl, rfl, rfl⟩

/-- For every input, root, state, environment, certified policy and
scope handler, opening returns a fresh cursor on a permutation of the
rows and preserves state. Proof sketch: small scans return directly.
For a larger scan apply {name}`open_many` to the policy witness. -/
theorem open_concrete (input : ScanInput) (root : RequestScope) (s : S)
    (env : Inputs SqliteRequest.semantics G) (pick : Policy SqliteRequest.semantics)
    (scope : Scopes Scope (Machine Id S F G)) :
    ∃ rows c, rows.Perm input.rows ∧ input.Starts root rows c ∧
      (input.openCursor root).fold (env.concrete pick scope) s = .ret (.ok (some c)) s := by
  by_cases small : input.rows.length ≤ 1
  · obtain ⟨c, st, ret⟩ := input.open_small (S := S) (F := F) (G := G) (Scope := Scope) root small
    rw [ret]
    exact ⟨_, c, List.Perm.refl _, st, rfl⟩
  obtain ⟨next, call, law⟩ := input.open_many (S := S) (F := F) (G := G) (Scope := Scope)
    root (Nat.lt_of_not_ge small)
  have engine : SqliteRequest.semantics.origin (input.orderRequest root).kind = .engine := by
    rw [order_kind]; rfl
  let choice := pick (input.orderRequest root) engine
  obtain ⟨rows, c, ok, st, ret⟩ := law choice.val choice.property
  refine ⟨rows, c, input.arrange_perm _ _ ok, st, ?_⟩
  rw [call]
  simp only [Program.fold, Inputs.concrete]
  unfold Inputs.choose
  simp only [engine, ↓reduceDIte]
  change ((next choice.val).fold (env.concrete pick scope)) s = _
  rw [ret]; rfl

/-- For any scan of at least two occurrences, environment, scope handler,
root and state, the relational fold returns exactly the fresh cursors
built from index permutations with unchanged state. Proof sketch:
extract the engine answer from the bind, or supply each permutation as
a witness. In either direction {name}`open_many` fixes the result. -/
theorem open_relational (input : ScanInput) (root : RequestScope) (s : S)
    (env : Inputs SqliteRequest.semantics G) (scope : Scopes Scope (Machine ND S F G))
    (many : 1 < input.rows.length) (r : Result S F G (Option ScanCursor)) :
    (input.openCursor root).fold (env.relational scope) s r ↔
      ∃ order rows c, order.Perm (List.range input.rows.length) ∧ input.arrange order = some rows ∧
        input.Starts root rows c ∧ r = .ret (.ok (some c)) s := by
  obtain ⟨next, call, law⟩ := input.open_many (S := S) (F := F) (G := G) (Scope := Scope) root many
  have engine : SqliteRequest.semantics.origin (input.orderRequest root).kind = .engine := by
    rw [order_kind]; rfl
  rw [call]
  simp only [Program.fold, Inputs.relational]
  unfold Inputs.interpret
  simp only [engine, ↓reduceIte]
  constructor
  · rintro ⟨_, ⟨order, legal, rfl⟩, run⟩
    obtain ⟨rows, c, ok, st, ret⟩ := law order legal
    change (next order).fold (env.relational scope) s r at run
    rw [ret] at run
    refine ⟨order, rows, c, ?_, ok, st, run⟩
    rw [order_kind] at legal
    exact legal
  · rintro ⟨order, rows, c, legal, ok, st, rfl⟩
    have allowed : (input.orderRequest root).kind.permits order := by rw [order_kind]; exact legal
    obtain ⟨_, _, eq, start, ret⟩ := law order allowed
    rw [ok] at eq
    cases eq
    unfold Starts at st start
    cases st
    cases start
    refine ⟨_, ⟨order, allowed, rfl⟩, ?_⟩
    change (next order).fold (env.relational scope) s _
    rw [ret]; rfl

end Belay.Sqlite.Model.ScanInput
