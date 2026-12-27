module

public import Belay.Core.Nondeterminism

public section

set_option doc.verso true

/-! A symbolic execution can cover many concrete executions. The two
directions of inclusion give different evidence to the checker. -/

namespace Belay.Core

/-- Interpret a symbolic candidate as the concrete objects it represents.
An inconsistent candidate can denote the empty set. -/
structure Representation (S A : Type) where
  /-- All compatible concrete objects, including any observable outcomes. -/
  γ : S → ND A

namespace Representation

variable {S T U A B C : Type}

/-- Interpret a frontier by taking the union over its candidates. -/
@[expose] def frontier (r : Representation S A) (states : ND S) : ND A :=
  states >>= r.γ

/-- For every symbolic input, every concrete output in the {name}`frontier`
of the symbolic step is a result of running the concrete transition
on some input in that candidate's {name}`γ`. No converse is required. -/
def Sound (r : Representation S A) (t : Representation T B)
    (step : S → ND T) (run : A → ND B) : Prop :=
  ∀ s, t.frontier (step s) ≤ (r.γ s >>= run)

/-- For every symbolic input and every concrete input in its {name}`γ`,
each result of the concrete transition belongs to the {name}`frontier`
of the symbolic step. This allows spurious results. -/
def Covers (r : Representation S A) (t : Representation T B)
    (step : S → ND T) (run : A → ND B) : Prop :=
  ∀ s, (r.γ s >>= run) ≤ t.frontier (step s)

/-- For every symbolic input, the {name}`frontier` of the symbolic step
equals the set of all concrete transition results over the input's
{name}`γ`. This includes the case of an empty input denotation. -/
@[expose] def Exact (r : Representation S A) (t : Representation T B)
    (step : S → ND T) (run : A → ND B) : Prop :=
  ∀ s, t.frontier (step s) = (r.γ s >>= run)

/-- For every candidate and concrete object, the object belongs to the
{name}`frontier` of the restriction precisely when it belongs to the
original {name}`γ` and satisfies the evidence predicate. -/
@[expose] def Restricts (r : Representation S A) (step : S → ND S) (evidence : A → Prop) : Prop :=
  ∀ s a, r.frontier (step s) a ↔ r.γ s a ∧ evidence a

/-- For every symbolic input the proposed answers are exactly the
values of the view on the objects in the input's {name}`γ`. Taking
the identity view specifies complete concretization. -/
def Observes (r : Representation S A) (answers : S → ND B) (view : A → B) : Prop :=
  ∀ s, answers s = view <$> r.γ s

variable {r : Representation S A} {t : Representation T B} {u : Representation U C}
  {f : S → ND T} {g : T → ND U} {p : A → ND B} {q : B → ND C}

/-- An implementation is exact for all inputs precisely when it is
sound and covers every transition. Proof sketch: split equality into
both inclusions and apply antisymmetry pointwise. -/
theorem exact_iff : r.Exact t f p ↔ r.Sound t f p ∧ r.Covers t f p := by
  constructor
  · intro h
    exact ⟨fun s => by rw [h s]; exact ND.le_refl _, fun s => by rw [h s]; exact ND.le_refl _⟩
  · exact fun ⟨hs, hc⟩ s => ND.le_antisymm (hs s) (hc s)

/-- For any two sound steps with matching intermediate representations,
their composition is sound for the concrete composition.
Proof sketch: reassociate the unions and apply monotonicity twice. -/
theorem Sound.bind (first : r.Sound t f p) (second : t.Sound u g q) :
    r.Sound u (fun s => f s >>= g) (fun a => p a >>= q) := by
  intro s
  change ((f s >>= g) >>= u.γ) ≤ _
  rw [bind_assoc]
  refine ND.le_trans (ND.bind_mono (ND.le_refl _) second) ?_
  simpa only [frontier, bind_assoc] using
    (ND.bind_mono (first s) (fun b => ND.le_refl (q b)))

/-- For any two covering steps with matching intermediate representations,
their composition covers the concrete composition.
Proof sketch: apply monotonicity first to the input frontier and then
to every intermediate candidate. -/
theorem Covers.bind (first : r.Covers t f p) (second : t.Covers u g q) :
    r.Covers u (fun s => f s >>= g) (fun a => p a >>= q) := by
  intro s
  change _ ≤ ((f s >>= g) >>= u.γ)
  rw [bind_assoc]
  refine ND.le_trans ?_ (ND.bind_mono (ND.le_refl _) second)
  simpa only [frontier, bind_assoc] using
    (ND.bind_mono (first s) (fun b => ND.le_refl (q b)))

/-- The composition of any two exact steps implements their concrete
composition exactly. Proof sketch: compose both directions separately. -/
theorem Exact.bind (first : r.Exact t f p) (second : t.Exact u g q) :
    r.Exact u (fun s => f s >>= g) (fun a => p a >>= q) :=
  exact_iff.mpr ⟨(exact_iff.mp first).1.bind (exact_iff.mp second).1,
    (exact_iff.mp first).2.bind (exact_iff.mp second).2⟩

/-- For any two exact restrictions on the same representation, their
composition retains exactly the objects satisfying both predicates.
Proof sketch: factor the second restriction through the intermediate
candidate, then use the first restriction in both directions. -/
theorem Restricts.bind {left right : S → ND S} {e₁ e₂ : A → Prop}
    (first : r.Restricts left e₁) (second : r.Restricts right e₂) :
    r.Restricts (fun s => left s >>= right) (fun a => e₁ a ∧ e₂ a) := by
  intro s a
  rw [frontier, bind_assoc, ND.bind_apply]
  constructor
  · rintro ⟨mid, before, after⟩
    obtain ⟨belongs, last⟩ := (second mid a).mp after
    obtain ⟨initial, prior⟩ := (first s a).mp (by
      rw [frontier, ND.bind_apply]
      exact ⟨mid, before, belongs⟩)
    exact ⟨initial, prior, last⟩
  · rintro ⟨initial, prior, last⟩
    have intermediate := (first s a).mpr ⟨initial, prior⟩
    rw [frontier, ND.bind_apply] at intermediate
    obtain ⟨mid, before, belongs⟩ := intermediate
    exact ⟨mid, before, (second mid a).mpr ⟨belongs, last⟩⟩

/-- After any exact restriction and exact observation, an answer is
available on some surviving candidate exactly when a compatible original
object satisfies the evidence and gives that answer. Proof sketch:
eliminate the candidate using the restriction law in each direction. -/
theorem Restricts.observe {step : S → ND S} {e : A → Prop}
    {answers : S → ND B} {view : A → B} (restrict : r.Restricts step e)
    (observe : r.Observes answers view) (s : S) (b : B) :
    (step s >>= answers) b ↔ ∃ a, r.γ s a ∧ e a ∧ b = view a := by
  rw [ND.bind_apply]
  constructor
  · rintro ⟨mid, member, seen⟩
    rw [observe, ND.map_apply] at seen
    obtain ⟨a, belongs, same⟩ := seen
    obtain ⟨initial, evidence⟩ := (restrict s a).mp (by
      rw [frontier, ND.bind_apply]
      exact ⟨mid, member, belongs⟩)
    exact ⟨a, initial, evidence, same⟩
  · rintro ⟨a, initial, evidence, same⟩
    have intermediate := (restrict s a).mpr ⟨initial, evidence⟩
    rw [frontier, ND.bind_apply] at intermediate
    obtain ⟨mid, member, belongs⟩ := intermediate
    refine ⟨mid, member, ?_⟩
    rw [observe, ND.map_apply]
    exact ⟨a, belongs, same⟩

end Representation
end Belay.Core

namespace Belay.Core.Symbolic

/-- A witness and components that vary parts of it. Use the empty list
for an exact state, for example when all rows have known physical keys. -/
structure Candidate (State Component : Type) where
  /-- Concrete state before replacing any component. -/
  witness : State
  /-- Each component makes one choice, possibly for several locations. -/
  components : List Component := []

/-- Alternative candidates. Use an empty list when no state is possible. -/
abbrev Frontier (State Component : Type) := List (Candidate State Component)

variable {S C : Type}

/-- Reconstruct each state by applying one permitted change per component.
For example, one component can update both a live table and its snapshot.
Use an empty list to retain the original state. -/
@[expose] def product (apply : C → S → ND S) : List C → S → ND S
  | [], s => pure s
  | c :: cs, s => apply c s >>= product apply cs

/-- Interpret a candidate as the product of its local alternatives.
For concrete states use a candidate with no components. -/
@[expose] def representation (apply : C → S → ND S) : Representation (Candidate S C) S :=
  ⟨fun c => product apply c.components c.witness⟩

/-- Interpret alternatives by union. For example, two correlated pairs
admit either pair. Use one candidate for an independent product. -/
@[expose] def denote (apply : C → S → ND S) (xs : Frontier S C) : ND S :=
  (representation apply).frontier (fun c => c ∈ xs)

variable {apply : C → S → ND S}

/-- Each component can leave the witness unchanged. This condition
alone says nothing about validity of combinations in a SQL history. -/
def Candidate.Stable (c : Candidate S C) (step : C → S → ND S) : Prop :=
  ∀ x ∈ c.components, step x c.witness c.witness

/-- Every stable candidate represents its witness. Proof sketch: choose
the unchanged state at each component and finish with the empty product. -/
theorem Candidate.witness_mem (c : Candidate S C) (h : c.Stable apply) :
    (representation apply).γ c c.witness := by
  obtain ⟨s, cs⟩ := c
  change ∀ x ∈ cs, apply x s s at h
  change product apply cs s s
  induction cs with
  | nil => simp [product]
  | cons x xs ih =>
    rw [product, ND.bind_apply]
    exact ⟨s, h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

/-- For any two lists, reconstruction of their concatenation first
reconstructs the prefix, then runs the suffix on each intermediate state.
Proof sketch: induct over the prefix and reassociate the binds. -/
theorem product_append (xs ys : List C) (s : S) :
    product apply (xs ++ ys) s = (product apply xs s >>= product apply ys) := by
  induction xs generalizing s with
  | nil => simp [product]
  | cons x xs ih => simp only [List.cons_append, product, bind_assoc, funext ih]

/-- Every adjacent pair may exchange places if the two changes commute
at every state. Proof sketch: separate prefix, pair and
suffix, then rewrite the pair before composing the suffix. -/
theorem product_swap (xs ys : List C) (x y : C) (s : S)
    (commute : ∀ a, (apply x a >>= apply y) = (apply y a >>= apply x)) :
    product apply (xs ++ x :: y :: ys) s = product apply (xs ++ y :: x :: ys) s := by
  rw [product_append, product_append]
  congr 1
  funext a
  simp only [product, ← bind_assoc, commute a]

/-- A state belongs to the union exactly when one listed candidate realizes it.
Proof sketch: unfold the frontier union by definitional equality. -/
theorem denote_iff (xs : Frontier S C) (b : S) :
    denote apply xs b ↔ ∃ c ∈ xs, product apply c.components c.witness b := by rfl

/-- Two candidates with a shared witness, prefix and suffix can merge
into one if, for every input and output state, the joint change holds
exactly when either individual change holds. Proof sketch: split reconstruction at the prefix, then distribute
the existential choices over the union. -/
theorem regroup (xs ys : List C) (x y joint : C) (s : S)
    (union : ∀ a b, apply joint a b ↔ apply x a b ∨ apply y a b) :
    denote apply [⟨s, xs ++ x :: ys⟩, ⟨s, xs ++ y :: ys⟩] =
      denote apply [⟨s, xs ++ joint :: ys⟩] := by
  apply ND.ext
  intro b
  rw [denote_iff, denote_iff]
  simp [List.mem_cons, product_append, ND.bind_apply, product, union, or_and_right,
    exists_or, and_or_left]

/-- If one component permits exactly its input on every state reached
through the prefix, removing it preserves the product. Proof sketch:
substitute the identity at each reachable state in both directions. -/
theorem remove_determined (xs ys : List C) (x : C) (s : S)
    (fixed : ∀ a, product apply xs s a → apply x a = pure a) :
    product apply (xs ++ x :: ys) s = product apply (xs ++ ys) s := by
  rw [product_append, product_append]
  apply ND.ext
  intro b
  rw [ND.bind_apply, ND.bind_apply]
  apply exists_congr
  intro a
  exact and_congr_right fun h => by simp [product, fixed a h]

/-- Suppose the union of the alternatives at the witness is exactly
the first component's result intersected with predicate {lit}`p`. Suppose
every suffix transition preserves and reflects {lit}`p`. Then each state
belongs to the new union exactly when the original product admits it
and it satisfies {lit}`p`. Proof sketch: factor
through the first intermediate state and transport its observation
along the suffix. -/
theorem restrict_head (xs : List C) (x : C) (choices : List C) (s : S) (p : S → Prop)
    (keep : ∀ a, (∃ c ∈ choices, apply c s a) ↔ apply x s a ∧ p a)
    (frame : ∀ a b, product apply xs a b → (p a ↔ p b)) (b : S) :
    denote apply (choices.map fun y => ⟨s, y :: xs⟩) b ↔ product apply (x :: xs) s b ∧ p b := by
  rw [denote_iff, product, ND.bind_apply]
  constructor
  · rintro ⟨c, mem, h⟩
    obtain ⟨y, member, rfl⟩ := List.mem_map.mp mem
    change product apply (y :: xs) s b at h
    rw [product, ND.bind_apply] at h
    obtain ⟨a, h, ha⟩ := h
    obtain ⟨hit, ok⟩ := (keep a).mp ⟨y, member, h⟩
    exact ⟨⟨a, hit, ha⟩, (frame a b ha).mp ok⟩
  · rintro ⟨⟨a, h, ha⟩, ok⟩
    obtain ⟨y, member, hit⟩ := (keep a).mpr ⟨h, (frame a b ha).mpr ok⟩
    refine ⟨⟨s, y :: xs⟩, List.mem_map.mpr ⟨y, member, rfl⟩, ?_⟩
    change product apply (y :: xs) s b
    rw [product, ND.bind_apply]
    exact ⟨a, hit, ha⟩

/-- If all changes in a product commute in pairs, every reordering
denotes the same states at every input. Proof sketch: induct over the
permutation. Use adjacent exchange and transport membership through
the first permutation in a transitive step. -/
theorem product_perm {xs ys : List C} (order : xs.Perm ys)
    (commute : ∀ x ∈ xs, ∀ y ∈ xs, ∀ a, (apply x a >>= apply y) = (apply y a >>= apply x))
    (s : S) : product apply xs s = product apply ys s := by
  induction order generalizing s with
  | nil => rfl
  | cons x _ ih =>
    rw [product, product]
    congr 1
    funext a
    exact ih (fun y hy z hz => commute y (by simp [hy]) z (by simp [hz])) a
  | swap x y rest =>
    exact product_swap [] rest y x s (commute y (by simp) x (by simp))
  | trans p _ ih jh =>
    exact (ih commute s).trans (jh (fun x hx y hy =>
      commute x (p.mem_iff.mpr hx) y (p.mem_iff.mpr hy)) s)

/-- A consumer can stop as soon as it has enough evidence. For example,
a second distinct value disproves uniqueness. Use the continuation constructor
to request all alternatives. -/
inductive Step (Acc : Type) where
  /-- Continue with this accumulated evidence. -/
  | more (acc : Acc)
  /-- Retain this evidence and stop. -/
  | stop (acc : Acc)

/-- Record why an answer fold stopped. Only exhaustion permits exclusion. -/
inductive Stop where
  /-- No further alternatives exist. -/
  | exhausted
  /-- The next attempt exceeds the work limit. -/
  | budget
  /-- The consumer stopped before testing for exhaustion. -/
  | consumer
  deriving DecidableEq, Repr

/-- Progress over alternatives, including rejected probes. For example,
a membership check can stop at the first positive answer. -/
structure Progress (Acc : Type) where
  /-- Evidence accumulated before stopping. -/
  evidence : Acc
  /-- Remaining work units for the next component. -/
  remaining : Nat
  /-- Whether the evidence covers every attempt. -/
  reason : Stop

variable {A B Acc : Type}

/-- Fold successful probes into evidence until the consumer stops or
the work limit prevents further probes. Charge before probing. A rejected probe consumes one unit.
Use a probe that always returns {name}`some` to enumerate without filtering.
Use a zero limit to accept only an empty source. -/
@[expose] def foldAnswers (probe : A → Option B) (accept : Acc → B → Step Acc) :
    List A → Nat → Acc → Progress Acc
  | [], left, acc => ⟨acc, left, .exhausted⟩
  | _ :: _, 0, acc => ⟨acc, 0, .budget⟩
  | x :: xs, n + 1, acc =>
    match probe x with
    | none => foldAnswers probe accept xs n acc
    | some y =>
      match accept acc y with
      | .more next => foldAnswers probe accept xs n next
      | .stop next => ⟨next, n, .consumer⟩

/-- Keep the successful answers of a bounded prefix in source order.
Use {name}`foldAnswers` to consume them without building a list. -/
@[expose] def collect (probe : A → Option B) (xs : List A) (limit : Nat) : Progress (List B) :=
  let p := foldAnswers probe (fun acc b => .more (b :: acc)) xs limit []
  { p with evidence := p.evidence.reverse }

/-- Collecting into a reversed prefix extends it by precisely the accepted
part of the budgeted input and records exhaustion exactly at the end.
Proof sketch: induct over source elements and charge each before branching. -/
private theorem fold_prefix (probe : A → Option B) (xs : List A) (limit : Nat) (acc : List B) :
    let p := foldAnswers probe (fun acc b => .more (b :: acc)) xs limit acc
    p.evidence.reverse = acc.reverse ++ (xs.take limit).filterMap probe ∧
    p.remaining = limit - xs.length ∧ (p.reason = .exhausted ↔ xs.length ≤ limit) := by
  induction xs generalizing limit acc with
  | nil => simp [foldAnswers]
  | cons x xs ih =>
    cases limit with
    | zero => simp [foldAnswers]
    | succ n =>
      cases h : probe x with
      | none => simpa [foldAnswers, h] using ih n acc
      | some b => simpa [foldAnswers, h] using ih n (b :: acc)

/-- For any source and probe, collection returns the successful values
in the allowed prefix and the exact unused budget. It certifies exhaustion
if and only if the entire source fits. Proof sketch: specialize the
accumulator invariant to an empty prefix. -/
theorem collect_spec (probe : A → Option B) (xs : List A) (limit : Nat) :
    let p := collect probe xs limit
    p.evidence = (xs.take limit).filterMap probe ∧
    p.remaining = limit - xs.length ∧ (p.reason = .exhausted ↔ xs.length ≤ limit) := by
  simpa [collect] using fold_prefix probe xs limit []

end Belay.Core.Symbolic
