import BelaySqlite.Traversal
import BelaySqlite.DecisionLaws
import BelayRelational.Finite.Laws
import BelaySqliteDomain.Exec

set_option doc.verso true

/-! A hidden access route can affect bare values. It cannot change the
aggregate projection, including the decision to raise an error. -/

namespace BelaySqlite.Traversal
open BelayFoundations.Exec

/-- At every public world the hidden binary decision permits precisely
the two branch results. Proof sketch: each answer in the decision domain
is zero or one and both are legal. -/
theorem alternatives_exact {α : Type} (site : Decision) (read : Bool → α)
    (u : World Public) (o : End α) :
    allowed (alternatives site read) u o ↔
      o = .value (read false) ∨ o = .value (read true) := by
  change Spec.bind (Spec.choose (I := Public) (fun _ : Fin 2 => True))
    (fun i => Spec.lift (.ret (read (i.val == 1)))) u o ↔ _
  rw [Spec.choose_bind]
  constructor
  · rintro ⟨i, _, e⟩
    change End.value (read (i.val == 1)) = o at e
    rw [← e]
    cases (i.val == 1) <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩

/-- For any integer, the danger test holds exactly when the SQLite
scalar ABS evaluator reports a function error. -/
theorem dangerous_iff (i : Int) :
    dangerous (some i) = true ↔
      Belay.Sqlite.Model.Resolved.ScalarFunction.apply .abs [.integer i] = .error .error := by
  simp [dangerous, Belay.Sqlite.Model.Resolved.ScalarFunction.apply]

/-- On every demanded group, overflow occurs exactly when any call uses
ABS and the group contains the minimum integer. A rejected HAVING result
does not exempt that group. -/
theorem summarize_overflow (q : Query) (k : Cell) (vs : List Cell) :
    summarize q k vs = .error .overflow ↔
      .absMax ∈ q.calls ∧ some (-9223372036854775808) ∈ vs := by
  have hazard : vs.any dangerous = true ↔ some (-9223372036854775808) ∈ vs := by
    simp [dangerous]
  unfold summarize
  split
  · rename_i h
    simpa [hazard] using h
  · rename_i h
    have hn : ¬(.absMax ∈ q.calls ∧ some (-9223372036854775808) ∈ vs) := by simpa [hazard] using h
    simp only [hn, iff_false]
    cases q.having <;> simp <;> split <;> simp

/-- Sorting a permutation of integers and NULLs gives the same sequence.
Proof sketch: prove totality, transitivity and antisymmetry by cases on
NULL. Apply uniqueness of a pairwise sorted permutation. -/
private theorem sorted {xs ys : List Cell} (perm : xs.Perm ys) :
    xs.mergeSort asc = ys.mergeSort asc := by
  have trans : ∀ a b c, asc a b → asc b c → asc a c := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [asc] <;> omega
  have total : ∀ a b, (asc a b || asc b a) = true := by
    intro a b
    cases a <;> cases b <;> simp [asc] <;> omega
  apply List.Perm.eq_of_pairwise (le := fun x y => asc x y = true)
  · intro a b _ _
    cases a <;> cases b <;> simp [asc] <;> omega
  · exact List.pairwise_mergeSort trans total _
  · exact List.pairwise_mergeSort trans total _
  · exact (List.mergeSort_perm _ _).trans (perm.trans (List.mergeSort_perm _ _).symm)

/-- Restricting permutations to the same group preserves every occurrence. -/
private theorem members_perm (q : Query) {xs ys : List Entry} (perm : xs.Perm ys) (k : Cell) :
    (members q xs k).Perm (members q ys k) := by
  simp only [members, Belay.Relational.Family.rows_select, Belay.Relational.Family.rows_ofList]
  exact perm.filter _

/-- Permutations give the same qualifying page or the same failure for
every query. Proof sketch: the key sequence and the entire function that
supplies payloads to demanded groups agree. The stopping rule therefore
inspects the same groups even under HAVING and OFFSET. -/
theorem page_perm (q : Query) {xs ys : List Entry} (perm : xs.Perm ys) :
    page q xs = page q ys := by
  have ks : keys q xs = keys q ys := by
    unfold keys
    rw [sorted (perm.map Entry.key)]
  have values : payloads q xs = payloads q ys := by
    funext k
    exact sorted ((members_perm q perm k).map Entry.value)
  unfold page
  rw [ks, values]

/-- Each selection step returns one of the input occurrences. By induction,
the final row is a member of the nonempty group. -/
private theorem winner (c : Option Call) (r : Entry) (rs : List Entry) :
    rs.foldl (choose c) r ∈ r :: rs := by
  induction rs generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    have h := ih (choose c r x)
    rcases List.mem_cons.mp h with e | m
    · rw [e]
      unfold choose
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)

/-- A returned representative for any group is a real input occurrence.
When grouping is enabled that same occurrence carries the grouping key.
Proof sketch: the fold selects from the restricted family. Project the
selection predicate and its membership together. -/
theorem representative_mem (q : Query) (xs : List Entry) (k : Cell) {r : Entry}
    (h : representative q xs k = some r) :
    r ∈ xs ∧ (q.grouped = true → r.key = k) := by
  have m : r ∈ members q xs k := by
    unfold representative at h
    split at h
    · contradiction
    · rename_i x rs e
      rw [e, ← Option.some.inj h]
      exact winner _ _ _
  simp [members] at m
  exact ⟨m.1, fun g => by simpa [g] using m.2⟩

/-- The selected key agrees for grouped permutations, including an
empty group. A global aggregation has no such guarantee. -/
private theorem grouped_key (q : Query) (g : q.grouped = true) {xs ys : List Entry}
    (perm : xs.Perm ys) (k : Cell) :
    (representative q xs k).bind Entry.key = (representative q ys k).bind Entry.key := by
  have empty (rs : List Entry) : representative q rs k = none ↔ members q rs k = [] := by
    unfold representative
    cases members q rs k <;> simp
  cases h : representative q xs k with
  | none =>
    rw [(empty ys).mpr ((members_perm q perm k).symm.trans (by rw [(empty xs).mp h])).eq_nil]
  | some a =>
    cases t : representative q ys k with
    | none =>
      have e : members q xs k = [] := ((members_perm q perm k).trans (by rw [(empty ys).mp t])).eq_nil
      rw [(empty xs).mpr e] at h
      contradiction
    | some b =>
      exact ((representative_mem _ _ _ h).2 g).trans ((representative_mem _ _ _ t).2 g).symm

/-- For every pair of permutations and either access choice on each side,
the projection agrees, including any SQL error. A caller may retain the
grouped key. The global bare key and tag are omitted.
Proof sketch: sort the same occurrences, apply the page law and recover
the selected key only for a grouped query. -/
theorem independent (q : Query) (keepKey : Bool) {xs ys : List Entry}
    (perm : xs.Perm ys) (a b : Bool) :
    projected q keepKey xs a = projected q keepKey ys b := by
  have layout (rs : List Entry) (i : Bool) : (access rs i).Perm rs := by
    cases i
    · exact List.Perm.refl _
    · exact List.mergeSort_perm _ _
  have actual := (layout xs a).trans (perm.trans (layout ys b).symm)
  unfold projected execute
  dsimp only
  rw [page_perm q actual]
  cases page q (access ys b) with
  | error => rfl
  | ok rows =>
    cases g : q.grouped
    · simp [Except.map]
    · simp [Except.map, List.map_map, Function.comp_def, grouped_key q g actual]

/-- For each input, projecting after the hidden traversal choice permits
exactly the scan's projected answer at every public world. Proof sketch:
both legal branches equal that answer by permutation independence. -/
theorem collapse (site : Decision) (q : Query) (keepKey : Bool) (xs : List Entry) :
    allowed (alternatives site (projected q keepKey xs)) =
      Spec.lift (.ret (projected q keepKey xs false)) := by
  funext u o
  apply propext
  rw [alternatives_exact, independent q keepKey (List.Perm.refl xs) true false]
  simp [Spec.lift, run, eq_comm]

/-- For every successful execution, the two bare fields of a result with
a representative come from a single input row. A grouped result uses
that row's key. Proof sketch: recover the emitted group from the final
projection, then transfer its selected occurrence back through the index. -/
theorem joint (q : Query) (xs : List Entry) (indexed : Bool) {rows : List Output}
    (ok : execute q xs indexed = .ok rows) {out : Output} (emitted : out ∈ rows) {r : Entry}
    (selected : out.source = some r) :
    r ∈ xs ∧ (q.grouped = true → r.key = out.summary.key) ∧
      out.columns true = r.key :: r.tag :: out.summary.values := by
  unfold execute at ok
  cases h : page q (access xs indexed) with
  | error => simp [h, Except.map] at ok
  | ok summaries =>
    simp [h, Except.map] at ok
    rw [← ok] at emitted
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp emitted
    have mem := representative_mem q (access xs indexed) g.key selected
    refine ⟨?_, mem.2, ?_⟩
    · cases indexed <;> simpa [access] using mem.1
    · change representative q (access xs indexed) g.key = some r at selected
      simp [Output.columns, selected]

end BelaySqlite.Traversal
