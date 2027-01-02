import SqliteMigration.Interaction
import BelaySqlite

set_option doc.verso true

/-! Compare the two delivery rules independently of how a query produces
its ranked results. A listed descriptor has no extra predicate witnesses. -/

namespace SqliteMigration.ReadDelivery
open Belay.Core Belay.Sqlite Belay.Sqlite.Interaction Belay.Sqlite.Model
open BelaySqlite (Decision Public Session allowed replay world)
open BelayFoundations.Exec (World End)
open BelaySqlite.Read (Arranged deliver allowed_deliver replay_deliver replay_deliver_empty)

/-- Represent a ranking by choosing the reference sample within every bag.
An empty group stays empty and equal occurrences are all retained. -/
def groups (r : Bags.Ranked (List Value)) : List (List (List Value)) :=
  List.map (·.sample Resolved.rowOrder) r

/-- For every ranking and every row list, arranging the sampled groups
permits exactly the reference arrangements. Proof sketch: each sample
represents its original bag. Induct over groups, splitting the same prefix
and suffix on both sides. -/
theorem arranged (r : Bags.Ranked (List Value)) (xs : List (List Value)) :
    Arranged (groups r) xs ↔ r.arrange xs := by
  induction r generalizing xs with
  | nil => simp [groups, Arranged]
  | cons g gs ih =>
    have bag (ys : List (List Value)) : ys.Perm (g.sample Resolved.rowOrder) ↔ g.arrange ys := by
      rw [← Bags.Bag.arrange_ofList_iff, Bags.Bag.ofList_sample]
    change Arranged (g.sample Resolved.rowOrder :: groups gs) xs ↔ _
    simp only [Arranged, bag, ih, Bags.Ranked.arrange_cons_apply]
    constructor
    · rintro ⟨first, rest, p, a, eq⟩
      exact ⟨first, p, rest, a, eq⟩
    · rintro ⟨first, p, rest, a, eq⟩
      exact ⟨first, rest, p, a, eq⟩

variable (key : Decision) (u : World Public)
    (permits : Bags.Ranked (List Value) → Prop)

/-- The concrete row replies of the replacement, viewed at the reference
host interface. A gap does not supply a reply. -/
def delivers (rs : List (Bags.Ranked (List Value))) (a : Reply) : Prop :=
  ∃ xs, allowed (deliver key (rs.map groups)) u (.value xs) ∧ a = .rows xs

/-- For every list of alternatives, decision key, public world and predicate,
the replacement delivers precisely the allowed reference replies. This also
covers empty lists. Proof sketch: choose one listed ranking and apply the
group correspondence to the actual row list. -/
theorem allowed_oneOf (rs : List (Bags.Ranked (List Value))) (a : Reply) :
    delivers key u rs a ↔ Reply.Allowed permits (.oneOf rs) a := by
  cases a with
  | done | error => simp [delivers, Reply.Allowed]
  | rows xs =>
    simp [delivers, allowed_deliver, Reply.Allowed, Output.Permits]
    constructor
    · rintro ⟨_, ⟨r, mem, rfl⟩, h⟩
      exact ⟨r, mem, (arranged _ _).mp h⟩
    · rintro ⟨r, mem, h⟩
      exact ⟨_, ⟨r, mem, rfl⟩, (arranged _ _).mpr h⟩

/-- Every single ranking has precisely the same permitted replies in both
engines for all keys, public worlds and predicates. Proof sketch: reduce the
singleton list of alternatives in {name}`allowed_oneOf`. -/
theorem allowed_rows (r : Bags.Ranked (List Value)) (a : Reply) :
    delivers key u [r] a ↔ Reply.Allowed permits (.rows r) a := by
  rw [allowed_oneOf key u permits]
  cases a <;> simp [Reply.Allowed, Output.Permits]

/-- Run the replacement with all hidden positions set to zero.
A missing result has no sample. -/
def sample? (rs : List (Bags.Ranked (List Value))) : Option Reply :=
  match replay (world u (fun _ => 0)) (deliver key (rs.map groups)) with
  | .value xs => some (.rows xs)
  | .gap _ => none

/-- For every key, public world and list of alternatives, the zero replay
and reference samples coincide, including absence. Proof sketch: select
the first alternative if present and concatenate its group samples. -/
theorem sample_oneOf (rs : List (Bags.Ranked (List Value))) :
    sample? key u rs = Reply.sample? (.oneOf rs) := by
  cases rs with
  | nil => rw [sample?, List.map_nil, replay_deliver_empty]; rfl
  | cons first rest =>
    rw [sample?, List.map_cons, replay_deliver]
    simp [Reply.sample?, groups, sampleRows, List.flatMap_def]

/-- For every key, public world and ranking, the zero replay equals the
reference sample. Proof sketch: specialize {name}`sample_oneOf`. -/
theorem sample_rows (r : Bags.Ranked (List Value)) :
    sample? key u [r] = Reply.sample? (.rows r) :=
  sample_oneOf key u [r]

/-- A reference descriptor supplies all its ranked alternatives explicitly. -/
inductive Listed : Output → List (Bags.Ranked (List Value)) → Prop where
  /-- A single ranked result supplies a singleton list. -/
  | rows (r) : Listed (.rows r) [r]
  /-- The reference list of alternatives is already in sample order. -/
  | oneOf (rs) : Listed (.oneOf rs) rs

/-- Publish an end as a joint reply and session. A gap carries no response. -/
def publish (s : Session) : End (List (List Value)) → Option (BelaySqlite.Reply × Session)
  | .value xs => some (.rows xs, s)
  | .gap _ => none

/-- The reference continues with one listed read and unchanged connection.
The replacement admits exactly the delivery ends from those alternatives,
jointly with the advanced session. This is a premise on query evaluation. -/
def Matched (ctx : ResolveContext) (admit : Admission) (s : State) (q : Request) : Prop :=
  ∃ (out : Output) (rs : List (Bags.Ranked (List Value))) (d : Decision),
    Listed out rs ∧
    runScriptStep ctx s.clock s.index s.connection q.statement q.values = .continued out s.connection [] ∧
    ∀ o, admit (view s) (request q) o ↔ ∃ e, allowed (deliver d (rs.map groups)) u e ∧
      publish (view (s.advance s.connection)) e = o

/-- For every matched read both engines agree on stops, replies and their
projected successors. Proof sketch: a continuing step has a sample, so the
listed alternatives cannot be empty. Use the descriptor laws to match
each reply with the same unchanged connection and one advance. -/
theorem step (ctx : ResolveContext) (admit : Admission) (s : State) (q : Request)
    (h : Matched u ctx admit s q) : Step ctx admit s q := by
  obtain ⟨out, rs, d, kind, run, fresh⟩ := h
  let p := runScriptPermits ctx s.clock s.index s.connection q.statement q.values
  have ref (o : Run State Event Unit Reply) : Admits ctx s q o ↔
      ∃ a, Reply.Allowed p out a ∧ o = returned q a (s.advance s.connection) := by
    simp [Admits, run, RunStep.executions, p]
  have ok (a : Reply) : delivers d u rs a ↔ Reply.Allowed p out a := by
    cases kind with
    | rows r => exact allowed_rows d u p r a
    | oneOf => exact allowed_oneOf d u p _ a
  have nonempty : rs ≠ [] := by
    rintro rfl
    obtain ⟨a, ha⟩ := Reply.continued_sample run ⟨out, s.connection⟩ List.mem_cons_self
    obtain ⟨_, he, _⟩ := (ok a).mpr (Reply.sample_allowed p out ha)
    simp [allowed_deliver] at he
  constructor
  · change _ ↔ Admits ctx s q (stopped q)
    rw [fresh, ref]
    constructor
    · rintro ⟨e, he, eq⟩
      cases e <;> simp [allowed_deliver, nonempty, publish] at he eq
    · simp [stopped, returned]
  · intro a t
    change _ ↔ ∃ z, Admits ctx s q (returned q a z) ∧ view z = t
    rw [fresh]
    have right : (∃ z, Admits ctx s q (returned q a z) ∧ view z = t) ↔
        delivers d u rs a ∧ view (s.advance s.connection) = t := by
      simp only [ref, ok, returned, Run.mk.injEq, Outcome.ret.injEq]
      constructor
      · rintro ⟨_, ⟨_, ha, _, rfl, rfl⟩, ht⟩
        exact ⟨ha, ht⟩
      · rintro ⟨ha, rfl⟩
        exact ⟨_, ⟨_, ha, rfl, rfl, rfl⟩, rfl⟩
    rw [right]
    constructor
    · rintro ⟨e, he, eq⟩
      cases e with
      | gap => contradiction
      | value xs =>
        cases a <;> simp [publish, reply] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact ⟨⟨xs, he, rfl⟩, rfl⟩
    · rintro ⟨⟨xs, he, rfl⟩, rfl⟩
      exact ⟨_, he, rfl⟩

/-- If every scoped read at an invariant state is matched and one advance
of an unchanged connection preserves that invariant, then every finite
adaptive client in scope from an invariant start has exactly the same
projected observations in both engines. Proof sketch: each reply has the
one advanced successor, so the general client theorem applies with
{name}`step` and the advance hypothesis. -/
theorem clients {A : Type} (ctx : ResolveContext) (admit : Admission)
    (scope : Request → Prop) (inv : State → Prop)
    (reads : ∀ s, inv s → ∀ q, scope q → Matched u ctx admit s q)
    (stable : ∀ s, inv s → inv (s.advance s.connection))
    {p : Program Command A} (ok : InScope scope p) {s : State} (start : inv s)
    (o : Run Session Event Unit A) :
    (∃ r, Executes (specification ctx) p s r ∧ project r = o) ↔ Observes admit p (view s) o := by
  apply SqliteMigration.clients ctx admit scope inv
    (fun z hz q m => step u ctx admit z q (reads z hz q m)) _ ok start
  intro z hz q m a t h
  obtain ⟨_, _, _, _, run, _⟩ := reads z hz q m
  change Admits ctx z q (returned q a t) at h
  simp only [Admits, run, RunStep.executions, List.mem_singleton, exists_eq_left, returned,
    Run.mk.injEq, Outcome.ret.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact stable z hz

end SqliteMigration.ReadDelivery
