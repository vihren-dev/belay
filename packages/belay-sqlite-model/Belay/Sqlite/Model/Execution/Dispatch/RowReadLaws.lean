module

public import Belay.Sqlite.Model.Execution.Dispatch.RowReads
public import Belay.Sqlite.Model.Bags.PointLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowReads
import Belay.Sqlite.Model.Bags.BagLaws

public section

set_option doc.verso true

/-! A complete point search covers exactly the replies and their correlated layouts. -/

namespace Belay.Sqlite.Model.RowGroup

/-- For any inputs, earlier replies and remaining budget, a successful
collection returns precisely their union without duplicates if the earlier
replies were distinct. The number of additions is at most the budget.
Proof sketch: induction on the input. Only a new reply consumes a unit. -/
theorem collectReplies_spec {α : Type} [DecidableEq α] (xs seen : List α)
    (budget : Nat) (out : List α) (distinct : seen.Nodup)
    (ok : collectReplies xs seen budget = some out) :
    out.Nodup ∧ out.length ≤ seen.length + budget ∧
      ∀ a, a ∈ out ↔ a ∈ xs ∨ a ∈ seen := by
  induction xs generalizing seen budget with
  | nil =>
    simp only [collectReplies, Option.some.injEq] at ok
    subst out
    simp
    exact (List.reverse_perm seen).nodup_iff.mpr distinct
  | cons x xs ih =>
    simp only [collectReplies.eq_def (x :: xs) seen budget] at ok
    split at ok
    · rename_i found
      obtain ⟨nd, size, mem⟩ := ih seen budget distinct ok
      exact ⟨nd, size, fun a => by rw [mem, List.mem_cons]; grind⟩
    · rename_i fresh
      cases budget with
      | zero => contradiction
      | succ n =>
        obtain ⟨nd, size, mem⟩ := ih (x :: seen) n (List.nodup_cons.mpr ⟨fresh, distinct⟩) ok
        refine ⟨nd, by simp only [List.length_cons] at size; omega, fun a => ?_⟩
        rw [mem, List.mem_cons, List.mem_cons]
        grind

/-- Given any successful option map, each input has a matching output.
Proof sketch: decompose success into success at the head and on the tail. -/
private theorem mapped {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) (x : α) (member : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a rest ih =>
    rw [List.mapM_cons] at ok
    cases head : f a with
    | none => simp [head] at ok
    | some b =>
      cases tail : rest.mapM f with
      | none => simp [head, tail] at ok
      | some bs =>
        rw [head, tail] at ok
        change some (b :: bs) = some ys at ok
        cases ok
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨b, by simp, head⟩
        obtain ⟨y, mem, eq⟩ := ih bs tail later
        exact ⟨y, List.mem_cons_of_mem _ mem, eq⟩

open Bags.Assignment

/-- For any valid group, key, possible answer and successful probe,
the returned assignment represents exactly the original layouts with
that answer. Proof sketch: absence depends only on the common key set.
For a present answer use the exact pin law. -/
theorem probe_iff {g : RowGroup} (valid : g.assignment.Valid) (s : SqliteSystem) (k : Nat)
    (answer : Option (List Value)) (possible : answer ∈ g.assignment.answers k)
    {next : SqliteSystem × RowGroup} (ok : g.probe s k answer = some next)
    (rows : List (Nat × List Value)) :
    next.2.assignment.Realizes rows ↔ g.assignment.Realizes rows ∧ Answer rows k answer := by
  cases answer with
  | none =>
    change some (s, g) = some next at ok
    cases ok
    exact valid.after_answer k none possible rfl rows
  | some value =>
    unfold probe at ok
    cases pinned : g.assignment.pin k value with
    | none => simp [pinned] at ok
    | some t =>
      cases changed : g.assignment.replaceWitness t g.locations s with
      | none => simp [pinned, changed] at ok
      | some state =>
        simp only [pinned, Option.bind_eq_bind, Option.bind_some, changed, pure, Option.some.injEq] at ok
        subst next
        exact valid.after_answer k (some value) possible pinned rows

/-- For every valid group and successful search, every returned
assignment represents precisely the layouts matching some possible
reply. Proof sketch: each candidate comes from the successful map of
a collected answer. Apply {name}`probe_iff` to that answer. -/
theorem probes_sound {g : RowGroup} (valid : g.assignment.Valid) (s : SqliteSystem) (k budget : Nat)
    {results : List (SqliteSystem × RowGroup)} (ok : g.probes s k budget = some results)
    (next : SqliteSystem × RowGroup) (member : next ∈ results) :
    ∃ answer ∈ g.assignment.answers k, ∀ rows,
      next.2.assignment.Realizes rows ↔ g.assignment.Realizes rows ∧ Answer rows k answer := by
  unfold probes countProbes at ok
  cases listed : collectReplies (g.assignment.answers k) [] budget with
  | none => simp [listed] at ok
  | some replies =>
    rw [listed] at ok
    change replies.mapM (g.probe s k) = some results at ok
    obtain ⟨answer, mem, hit⟩ := mapM_option_mem _ _ _ ok next member
    have possible := (collectReplies_spec _ _ _ _ (by simp) listed).2.2 answer |>.mp mem
    simp only [List.not_mem_nil, or_false] at possible
    exact ⟨answer, possible, probe_iff valid s k answer possible hit⟩

/-- For every valid group and successful point search, a concrete
assignment of payloads survives with a given reply exactly when it
was previously possible and gives that reply at the selected key. An exhausted
budget or stale image has no such completeness guarantee.
Proof sketch: map successful probes in both directions. Every input
layout supplies its own reply, which survives duplicate removal. -/
theorem probes_iff {g : RowGroup} (valid : g.assignment.Valid) (s : SqliteSystem) (k budget : Nat)
    {results : List (SqliteSystem × RowGroup)} (ok : g.probes s k budget = some results)
    (rows : List (Nat × List Value)) (answer : Option (List Value)) :
    (∃ next ∈ results, g.probe s k answer = some next ∧
        answer ∈ g.assignment.answers k ∧ next.2.assignment.Realizes rows) ↔
      g.assignment.Realizes rows ∧ Answer rows k answer := by
  constructor
  · rintro ⟨next, _, hit, possible, layout⟩
    exact (probe_iff valid s k answer possible hit rows).mp layout
  · rintro ⟨layout, observed⟩
    have possible := (valid.answers_iff k answer).mpr ⟨rows, layout, observed⟩
    unfold probes countProbes at ok
    cases listed : collectReplies (g.assignment.answers k) [] budget with
    | none => simp [listed] at ok
    | some replies =>
      rw [listed] at ok
      change replies.mapM (g.probe s k) = some results at ok
      have mem := (collectReplies_spec _ _ _ _ (by simp) listed).2.2 answer
      obtain ⟨next, included, hit⟩ := mapped _ _ _ ok answer (mem.mpr (Or.inl possible))
      exact ⟨next, included, hit, possible, (probe_iff valid s k answer possible hit rows).mpr
        ⟨layout, observed⟩⟩

end Belay.Sqlite.Model.RowGroup
