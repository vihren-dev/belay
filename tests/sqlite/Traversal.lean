import BelaySqlite

/-! Installed-client checks for the two typed traversal contracts. The aggregate
read includes a bare-column extension distinct from the SQL resolver. -/

namespace TestTraversal
open BelaySqlite (Decision Public allowed validate)
open BelaySqlite.Traversal BelayFoundations.Exec

/-- All examples run one statement at the same address. -/
def site : Decision := ⟨0, 0, 0, 0, 0, 1⟩

/-- The first frozen MAX tie. The two winners have different tags. -/
def tied : List Entry :=
  [⟨some 1, some 5, some 10⟩, ⟨some 1, some 5, some 20⟩, ⟨some 1, some 3, some 30⟩]

/-- Grouped MAX and COUNT with one page position and one joint representative. -/
def query : Query := { first := .max, rest := [.count], limit := 1 }

/-- Delay column selection until the read chose a whole occurrence. -/
def full (q : Query) (xs : List Entry) :=
  alternatives site fun i => (execute q xs i).map (List.map (Output.columns true))

/-- Reduce a three-element sort using the defining split of merge sort. -/
private theorem three {α : Type} (a b c : α) (le : α → α → Bool) :
    [a, b, c].mergeSort le = List.merge (if le a b then [a, b] else [b, a]) [c] le := by
  rw [show [a, b, c] = [a, b] ++ [c] from rfl, List.mergeSort_append _ _ (by simp) (by simp),
      List.mergeSort_pair, List.mergeSort_singleton]

/-- The two equal maxima swap order under the covering index. -/
private theorem idx : access tied true = [tied[1], tied[0], tied[2]] := by
  unfold access
  simp [tied, three, asc]

/-- The scan sees one group containing both maxima and a smaller value. -/
private theorem pg : page query tied = .ok [⟨some 1, [some 5, some 3], none⟩] := by
  have ks : keys query tied = [some 1] := by
    simp [keys, query, tied, three, asc]
    rfl
  have v : payloads query tied = fun k => if k = some 1 then [some 3, some 5, some 5] else [] := by
    funext k
    by_cases h : k = some 1
    · simp [payloads, members, h, tied, query, three, asc]
    · simp [payloads, members, h, Ne.symm h, tied, query]
  unfold page
  rw [v, ks]
  rfl

/-- Keep the common page and recover the appropriate bare row. -/
private theorem answers (i : Bool) :
    (execute query tied i).map (List.map (Output.columns true)) =
      .ok [[some 1, some (if i then 20 else 10), some 5, some 3]] := by
  have perm : (access tied i).Perm tied := by
    cases i
    · exact List.Perm.refl _
    · exact List.mergeSort_perm _ _
  unfold execute
  dsimp only
  rw [page_perm query perm, pg]
  cases i
  · rfl
  · rw [idx]
    rfl

/-- The scan and index produce exactly the two observed tags in every public world. -/
example (u : World Public) (o : End (Except Failure (List (List Cell)))) :
    allowed (full query tied) u o ↔
      o = .value (.ok [[some 1, some 10, some 5, some 3]]) ∨ o = .value (.ok [[some 1, some 20, some 5, some 3]]) := by
  rw [full, alternatives_exact, answers, answers]
  rfl

/-- Both hidden decisions are executable and their checked logs recover the replies. -/
example (u : World Public) :
    validate u (full query tied) [⟨.choose site, 0⟩] = some (.value (.ok [[some 1, some 10, some 5, some 3]])) ∧
    validate u (full query tied) [⟨.choose site, 1⟩] = some (.value (.ok [[some 1, some 20, some 5, some 3]])) := by
  simp only [full, answers]
  exact ⟨rfl, rfl⟩

/-- On a global tie a mixed key and tag must still occur in the input.
Here no occurrence has key one and tag two. -/
example (i : Bool) {rows : List Output}
    (ok : execute { first := .count, rest := [.max], grouped := false }
      [⟨some 2, some 6, some 2⟩, ⟨some 1, some 6, some 1⟩] i = .ok rows)
    {o : Output} (member : o ∈ rows) :
    ¬ (o.source.bind Entry.key = some 1 ∧ o.source.bind Entry.tag = some 2) := by
  cases selected : o.source with
  | none => simp
  | some r =>
    have actual := (joint _ _ _ ok member selected).1
    simp at actual
    rcases actual with rfl | rfl <;> simp

/-- The projection can retain the grouped key and erase the access choice. -/
example : allowed (alternatives site (projected query true tied)) =
    Spec.lift (.ret (.ok [[some 1, some 5, some 3]])) := by
  rw [collapse]
  unfold projected execute
  dsimp only
  rw [show access tied false = tied from rfl, pg]
  rfl

/-- A late dangerous occurrence is behind the first key in ascending order. -/
def late : List Entry := [⟨some 1, some 4, some 1⟩, ⟨some 2, some (-9223372036854775808), some 2⟩]

/-- A key-ordered page does not demand the dangerous suffix. Ordering by
a hidden aggregate does. Both conclusions hold after hiding traversal. -/
example :
    allowed (alternatives site (projected { first := .absMax, limit := 1 } false late)) =
      Spec.lift (.ret (.ok [[some 4]])) ∧
    allowed (alternatives site
      (projected { first := .count, order := some .absMax, limit := 1 } false late)) =
      Spec.lift (.ret (.error .overflow)) := by
  rw [collapse, collapse]
  have ks (q : Query) (h : q.grouped = true) : keys q late = [some 1, some 2] := by
    simp [keys, late, h, asc]
    rfl
  have vs (q : Query) (h : q.grouped = true) :
      payloads q late = fun k => if k = some 1 then [some 4]
        else if k = some 2 then [some (-9223372036854775808)] else [] := by
    funext k
    by_cases one : k = some 1
    · simp [one, payloads, members, h, late]
    by_cases two : k = some 2
    · simp [two, payloads, members, h, late]
    simp [one, two, Ne.symm one, Ne.symm two, payloads, members, h, late]
  unfold projected execute
  dsimp only
  rw [show access late false = late from rfl]
  unfold page
  rw [ks _ rfl, vs _ rfl, ks _ rfl, vs _ rfl]
  exact ⟨rfl, rfl⟩

/-- Empty left table. A right-driven plan still evaluates ABS. -/
def joinRead := alternatives site (inner [] [⟨some 2, some (-9223372036854775808), none⟩])

/-- Two concrete logs give the empty reply and overflow at one public world. -/
example (u : World Public) :
    validate u joinRead [⟨.choose site, 0⟩] = some (.value (.ok [])) ∧
    validate u joinRead [⟨.choose site, 1⟩] = some (.value (.error .overflow)) :=
  ⟨rfl, rfl⟩

/-- Universal success on the wider scheduling profile is false, even
though the empty answer is permitted. -/
example (u : World Public) :
    allowed joinRead u (.value (.ok [])) ∧
    ¬ (allowed joinRead).Must u (fun o => ∃ rows, o = .value (.ok rows)) := by
  have empty : allowed joinRead u (.value (.ok [])) :=
    (alternatives_exact _ _ _ _).mpr (.inl rfl)
  have failure : allowed joinRead u (.value (.error .overflow)) :=
    (alternatives_exact _ _ _ _).mpr (.inr rfl)
  refine ⟨empty, fun must => ?_⟩
  obtain ⟨_, impossible⟩ := must.2 _ failure
  cases impossible

#print axioms alternatives_exact
#print axioms dangerous_iff
#print axioms summarize_overflow
#print axioms page_perm
#print axioms representative_mem
#print axioms joint
#print axioms independent
#print axioms collapse

end TestTraversal
