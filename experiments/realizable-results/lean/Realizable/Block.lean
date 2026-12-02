import Realizable.Lists

/-!
# Realizability of one query block

One query block is WHERE `p`, ORDER BY `le`, OFFSET `skip` and LIMIT `keep` over a table. Its
meaning is a set of ranked results (`meaningBlock`). Its evaluator is a deterministic list
function of the stored order of the table (`evalBlock`). The main law
(`observed_meaningBlock`) says: the lists that the meaning permits are exactly the
outputs of the evaluator on the stored orders of the table.
-/

namespace Belay.Experiments.Realizable

open Belay.Sqlite.Model.Bags

variable {α β γ : Type}

/-- The deterministic evaluator of one block on a stored order `l` of the table: filter,
stable insertion sort, then the slice of OFFSET and LIMIT. A block without ORDER BY uses
`le := fun _ _ => true`, and the sort keeps the stored order. -/
def evalBlock (p : α → Bool) (le : α → α → Bool) (skip : Nat) (keep : Option Nat)
    (l : List α) : List α :=
  slice skip keep (stableSort le (l.filter p))

/-- The meaning of one block on the bag `b` of the table: rank the filtered rows by `le`, then
apply the window of OFFSET and LIMIT to the tie groups. -/
def meaningBlock (p : α → Bool) (le : α → α → Bool) (skip : Nat) (keep : Option Nat)
    (b : Bag α) : ND (Ranked α) :=
  Ranked.rank le (b.filter p) >>= Ranked.window skip keep

/-- For each condition `p`, total and transitive `le`, offset `skip`, limit `keep` and list
`l`: the lists that the meaning of the block on the bag of `l` permits are exactly the values
of `evalBlock` on the permutations of `l`.
Proof sketch: the ranking is one value (`Ranked.rank_ofList`), and the window permits the
slices of its lists (`Ranked.window_arrange`). Those lists are the sorted permutations of
the filtered rows (`Ranked.arrange_rankLists`). A sorted permutation `M` is the filter of
some permutation of `l` (`exists_perm_filter_eq`), and the stable sort keeps it
(`stableSort_of_pairwise`). Conversely, the stable sort of the filter of a permutation is
such a sorted permutation. -/
theorem observed_meaningBlock (p : α → Bool) (le : α → α → Bool)
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (skip : Nat) (keep : Option Nat) (l : List α) :
    (meaningBlock p le skip keep (Bag.ofList l) >>= Ranked.arrange) =
      evalBlock p le skip keep <$> (Bag.ofList l).arrange := by
  simp only [meaningBlock, Bag.filter_ofList, Ranked.rank_ofList le total trans, pure_bind,
    Ranked.window_arrange]
  refine ND.ext fun L => ⟨?_, ?_⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨perm, sorted⟩ := (Ranked.arrange_rankLists le total trans _ M).mp hM
    obtain ⟨l', pl', el'⟩ := exists_perm_filter_eq p perm
    refine ⟨l', Bag.ofList_eq_iff.mpr pl', ?_⟩
    change slice skip keep M = slice skip keep (stableSort le (l'.filter p))
    rw [el', stableSort_of_pairwise le M sorted]
  · rintro ⟨l', hl', rfl⟩
    refine ⟨stableSort le (l'.filter p), (Ranked.arrange_rankLists le total trans _ _).mpr
      ⟨(stableSort_perm le _).trans ((Bag.ofList_eq_iff.mp hl').filter p),
        stableSort_sorted le trans total _⟩, rfl⟩

/-- Theorem A1 (realizable). For each `p`, total and transitive `le`, `skip`, `keep` and all
lists `l` and `L`, and each ranking `r`: if the meaning of the block on the bag of `l` permits
`r`, and `r` permits the list `L`, then `L` is the output of `evalBlock` on some
permutation `l'` of `l`. -/
theorem block_realizable (p : α → Bool) (le : α → α → Bool)
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (skip : Nat) (keep : Option Nat) (l L : List α) (r : Ranked α)
    (hr : meaningBlock p le skip keep (Bag.ofList l) r) (hL : r.arrange L) :
    ∃ l' : List α, l'.Perm l ∧ evalBlock p le skip keep l' = L := by
  have h := congrFun (observed_meaningBlock p le total trans skip keep l) L
  obtain ⟨l', hl', e⟩ := (Eq.mp h ⟨r, hr, hL⟩ : ∃ _, _)
  exact ⟨l', Bag.ofList_eq_iff.mp hl', e.symm⟩

/-- Theorem S1 (sample). For each `p`, total and transitive `le`, `skip`, `keep`, list `l`
and permutation `l'` of `l`: some ranking `r` that the meaning of the block on the bag of `l`
permits permits the output of `evalBlock` on `l'`. -/
theorem block_sample (p : α → Bool) (le : α → α → Bool)
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (skip : Nat) (keep : Option Nat) (l l' : List α) (hl' : l'.Perm l) :
    ∃ r, meaningBlock p le skip keep (Bag.ofList l) r ∧
      r.arrange (evalBlock p le skip keep l') := by
  have h := congrFun (observed_meaningBlock p le total trans skip keep l)
    (evalBlock p le skip keep l')
  exact Eq.mpr h ⟨l', Bag.ofList_eq_iff.mpr hl', rfl⟩

/-- For each set of rankings `m`, list function `g`, set of lists `a` and list function `f`:
if the lists that `m` permits are the values of `g` on `a`, then the values of `f` on the
lists that `m` permits are the values of `f ∘ g` on `a`. An order-dependent aggregate over a
realizable step is realizable. Only the monad laws are used. -/
theorem observed_map_of_observed {m : ND (Ranked α)} {g : List γ → List α} {a : ND (List γ)}
    (h : (m >>= Ranked.arrange) = g <$> a) (f : List α → β) :
    (m >>= fun r => f <$> r.arrange) = (f ∘ g) <$> a := by
  rw [← map_bind, h, comp_map]

/-- For each `p`, total and transitive `le`, `skip`, `keep`, aggregate `f` on lists and list
`l`: the values of `f` that the meaning permits, when `f` reads the ranked rows of the block in
a permitted order, are exactly the values of `f ∘ evalBlock` on the permutations of `l`. This
is the reading in which the outer aggregate keeps the tie groups of the block.
Proof: map `f` over both sides of `observed_meaningBlock`; `observed_map_of_observed` gives
the result. -/
theorem observed_aggregate (p : α → Bool) (le : α → α → Bool)
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (skip : Nat) (keep : Option Nat) (f : List α → β) (l : List α) :
    (meaningBlock p le skip keep (Bag.ofList l) >>= fun r => f <$> r.arrange) =
      (f ∘ evalBlock p le skip keep) <$> (Bag.ofList l).arrange :=
  observed_map_of_observed (observed_meaningBlock p le total trans skip keep l) f

/-- Aggregate realizable and sample. For each `p`, total and transitive `le`, `skip`, `keep`,
`f`, list `l` and value `v`: the meaning permits `v` if and only if `v` is `f` of the output of
`evalBlock` on some permutation of `l`. -/
theorem aggregate_realizable_iff (p : α → Bool) (le : α → α → Bool)
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (skip : Nat) (keep : Option Nat) (f : List α → β) (l : List α) (v : β) :
    (meaningBlock p le skip keep (Bag.ofList l) >>= fun r => f <$> r.arrange) v ↔
      ∃ l' : List α, l'.Perm l ∧ f (evalBlock p le skip keep l') = v := by
  rw [observed_aggregate p le total trans skip keep f l]
  exact ⟨fun ⟨l', hl', e⟩ => ⟨l', Bag.ofList_eq_iff.mp hl', e.symm⟩,
    fun ⟨l', hl', e⟩ => ⟨l', Bag.ofList_eq_iff.mpr hl', e.symm⟩⟩

end Belay.Experiments.Realizable
