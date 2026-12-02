import Realizable.Block

/-!
# Realizability of nested blocks

`SELECT … FROM (SELECT … FROM t WHERE p1 LIMIT …) WHERE p2 ORDER BY … LIMIT …`: an inner block
without ORDER BY, read as a bag by an outer block. One stored order of the table serves both
blocks. The key fact is that the outputs of the inner block on the stored orders are closed
under permutation (`evalBlock_trivial_perm_closed`). An inner block with ORDER BY can lose
this closure: `Counterexample.lean` shows a two-row case where it fails, and realizability
fails with it. It does not always lose it: with `LIMIT 1` each output has at most one row,
so the outputs are trivially closed.
-/

namespace Belay.Experiments.Realizable

open Belay.Sqlite.Model.Bags

variable {α β γ : Type}

/-- For each `p1`, `skip`, `keep` and all lists `l`, `l'` and `M`: if `l'` is a permutation of
`l` and `M` is a permutation of the output of the block without ORDER BY on `l'`, then `M` is
the output of that block on some permutation `l''` of `l`.
Proof sketch: without ORDER BY the block is a slice of the filter. Permute the filter so that
its slice is `M` (`exists_perm_slice_eq`), then permute `l` so that its filter is that
list (`exists_perm_filter_eq`). -/
theorem evalBlock_trivial_perm_closed (p : α → Bool) (skip : Nat) (keep : Option Nat)
    {l l' M : List α} (hl' : l'.Perm l)
    (h : M.Perm (evalBlock p (fun _ _ => true) skip keep l')) :
    ∃ l'' : List α, l''.Perm l ∧ evalBlock p (fun _ _ => true) skip keep l'' = M := by
  rw [evalBlock, stableSort_trivial] at h
  obtain ⟨F, pF, eF⟩ := exists_perm_slice_eq skip keep h
  obtain ⟨l'', pl'', el''⟩ := exists_perm_filter_eq p (pF.trans (hl'.filter p))
  exact ⟨l'', pl'', by rw [evalBlock, stableSort_trivial, el'', eF]⟩

/-- Composition. For each set of rankings `m1`, outer meaning `m2` on bags, set of sources
`a`, and list functions `g1` and `g2`. Assume: (1) the lists that `m1` permits are the values
of `g1` on `a`; (2) each permutation of a value of `g1` on `a` is itself a value of `g1` on
`a`; (3) for each list `M`, the lists that `m2` permits on the bag of `M` are the values of
`g2` on the permutations of `M`. Then the lists that `m1` followed by `m2` on the rows of the
ranking permit are exactly the values of `g2 ∘ g1` on `a`.
Proof sketch: a ranking of `m1` has the rows of each list that it permits, so `m2` reads the
bag of a value `g1 c`. By (3) the outer result is `g2` of a permutation of `g1 c`, which (2)
turns into `g1 c'`. Conversely, `g2 (g1 c)` is the outer result on the permutation `g1 c`
itself. -/
theorem observed_bind_toBag {m1 : ND (Ranked α)} {m2 : Bag α → ND (Ranked β)}
    {a : ND γ} {g1 : γ → List α} {g2 : List α → List β}
    (h1 : (m1 >>= Ranked.arrange) = g1 <$> a)
    (closed : ∀ c M, a c → M.Perm (g1 c) → ∃ c', a c' ∧ g1 c' = M)
    (h2 : ∀ M, (m2 (Bag.ofList M) >>= Ranked.arrange) = g2 <$> (Bag.ofList M).arrange) :
    ((m1 >>= fun r => m2 r.toBag) >>= Ranked.arrange) = (g2 ∘ g1) <$> a := by
  have toBag_eq {r : Ranked α} {L : List α} (h : r.arrange L) : r.toBag = Bag.ofList L :=
    ((Bag.arrange_apply _ _).mp (Ranked.arrange_toBag h)).symm
  have H1 (L : List α) : (∃ r, m1 r ∧ r.arrange L) ↔ ∃ c, a c ∧ L = g1 c := by
    rw [← ND.bind_apply, h1, ND.map_apply]
  have H2 (M : List α) (L : List β) : (∃ r, m2 (Bag.ofList M) r ∧ r.arrange L) ↔
      ∃ M', (Bag.ofList M).arrange M' ∧ L = g2 M' := by
    rw [← ND.bind_apply, h2, ND.map_apply]
  refine ND.ext fun L => ?_
  simp only [ND.bind_apply, ND.map_apply, Function.comp_apply]
  constructor
  · rintro ⟨r2, ⟨r1, hr1, hr2⟩, hL⟩
    obtain ⟨L1, hL1⟩ := Ranked.arrange_nonempty r1
    rw [toBag_eq hL1] at hr2
    obtain ⟨M, hM, rfl⟩ := (H2 L1 L).mp ⟨r2, hr2, hL⟩
    obtain ⟨c, hc, rfl⟩ := (H1 L1).mp ⟨r1, hr1, hL1⟩
    obtain ⟨c', hc', rfl⟩ := closed c M hc (Bag.ofList_eq_iff.mp hM)
    exact ⟨c', hc', rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨r1, hr1, hL1⟩ := (H1 (g1 c)).mpr ⟨c, hc, rfl⟩
    obtain ⟨r2, hr2, hL⟩ := (H2 (g1 c) (g2 (g1 c))).mpr ⟨g1 c, rfl, rfl⟩
    exact ⟨r2, ⟨r1, hr1, by rw [toBag_eq hL1]; exact hr2⟩, hL⟩

/-- The evaluator of the nested query on a stored order `l`: the outer block on the output of
the inner block without ORDER BY. -/
def evalNested (p1 : α → Bool) (skip1 : Nat) (keep1 : Option Nat) (p2 : α → Bool)
    (le2 : α → α → Bool) (skip2 : Nat) (keep2 : Option Nat) (l : List α) : List α :=
  evalBlock p2 le2 skip2 keep2 (evalBlock p1 (fun _ _ => true) skip1 keep1 l)

/-- The meaning of the nested query on the bag `b`: the inner block without ORDER BY, then
the outer block on the rows of the inner ranking. -/
def meaningNested (p1 : α → Bool) (skip1 : Nat) (keep1 : Option Nat) (p2 : α → Bool)
    (le2 : α → α → Bool) (skip2 : Nat) (keep2 : Option Nat) (b : Bag α) : ND (Ranked α) :=
  meaningBlock p1 (fun _ _ => true) skip1 keep1 b >>= fun r =>
    meaningBlock p2 le2 skip2 keep2 r.toBag

/-- For all `p1`, `skip1`, `keep1`, `p2`, total and transitive `le2`, `skip2`, `keep2` and
each list `l`: the lists that the nested meaning on the bag of `l` permits are exactly the
values of `evalNested` on the permutations of `l`. One stored order serves both blocks.
Proof sketch: `observed_bind_toBag` with the inner block law, the outer block law (both
`observed_meaningBlock`) and the closure of the inner outputs
(`evalBlock_trivial_perm_closed`). -/
theorem observed_meaningNested (p1 : α → Bool) (skip1 : Nat) (keep1 : Option Nat)
    (p2 : α → Bool) (le2 : α → α → Bool)
    (total : ∀ x y, (le2 x y || le2 y x) = true)
    (trans : ∀ x y z, le2 x y = true → le2 y z = true → le2 x z = true)
    (skip2 : Nat) (keep2 : Option Nat) (l : List α) :
    (meaningNested p1 skip1 keep1 p2 le2 skip2 keep2 (Bag.ofList l) >>= Ranked.arrange) =
      evalNested p1 skip1 keep1 p2 le2 skip2 keep2 <$> (Bag.ofList l).arrange :=
  observed_bind_toBag
    (observed_meaningBlock p1 _ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) skip1 keep1 l)
    (fun _ _ hc hM =>
      let ⟨l'', pl'', e⟩ := evalBlock_trivial_perm_closed p1 skip1 keep1
        (Bag.arrange_ofList_iff.mp hc) hM
      ⟨l'', Bag.arrange_ofList_iff.mpr pl'', e⟩)
    (observed_meaningBlock p2 le2 total trans skip2 keep2)

/-- Nested realizable and sample. For the same parameters, each list `l` and each list `L`:
the nested meaning on the bag of `l` permits `L` (through some ranking) if and only if `L` is
the output of `evalNested` on some permutation `l'` of `l`. -/
theorem nested_realizable_iff (p1 : α → Bool) (skip1 : Nat) (keep1 : Option Nat)
    (p2 : α → Bool) (le2 : α → α → Bool)
    (total : ∀ x y, (le2 x y || le2 y x) = true)
    (trans : ∀ x y z, le2 x y = true → le2 y z = true → le2 x z = true)
    (skip2 : Nat) (keep2 : Option Nat) (l L : List α) :
    (∃ r, meaningNested p1 skip1 keep1 p2 le2 skip2 keep2 (Bag.ofList l) r ∧ r.arrange L) ↔
      ∃ l' : List α, l'.Perm l ∧ evalNested p1 skip1 keep1 p2 le2 skip2 keep2 l' = L := by
  have h := congrFun (observed_meaningNested p1 skip1 keep1 p2 le2 total trans skip2 keep2 l) L
  exact ⟨fun hm => let ⟨l', hl', e⟩ := (Eq.mp h hm : ∃ _, _)
      ⟨l', Bag.ofList_eq_iff.mp hl', e.symm⟩,
    fun ⟨l', hl', e⟩ => Eq.mpr h ⟨l', Bag.ofList_eq_iff.mpr hl', e.symm⟩⟩

end Belay.Experiments.Realizable
