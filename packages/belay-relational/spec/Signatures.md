# Public extension signatures

Each heading fixes the defining module for its declarations. Compare
compiler-reported types and owners under the package Lean pin, including
all implicit arguments. Whitespace has no significance.

## BelayRelational.Keys

```text
Belay.Relational.Keys.position {K : Type} [DecidableEq K] (codes : List (K × Nat)) (c : K) : Nat
Belay.Relational.Keys.chooseMod {A I K : Type} [DecidableEq K] (k : A → K) (r : Family I A) (codes : List (K × Nat)) :
  Keys.Section k r
```

## BelayRelational.Keys.Laws

```text
Belay.Relational.Keys.choose_complete {A I K : Type} [DecidableEq K] (k : A → K) (r : Family I A)
  (s : Keys.Section k r) : ∃ codes, Keys.chooseMod k r codes = s
Belay.Relational.Keys.labels_prefix {A K : Type} [DecidableEq K] (k : A → K) (xs ys : List A) :
  (Keys.labels k xs).ids <+: (Keys.labels k (xs ++ ys)).ids
```

## BelayRelational.Order.Page

```text
Belay.Relational.Order.cut {A : Type} (xs : List A) (d n : Nat) : List A
Belay.Relational.Order.cut_eq {A : Type} (xs : List A) (d n : Nat) : Order.cut xs d n = List.take n (List.drop d xs)
Belay.Relational.Order.windowPage {A : Type} (keep : A → Bool) (xs : List A) (d n : Nat) : List A
```

## BelayRelational.Order

```text
Belay.Relational.Order.Peers.ways {A : Type} (q : Order.Ranking A) [DecidableRel q.le] : List A → Nat
Belay.Relational.Order.Peers.mix {A : Type} (q : Order.Ranking A) [DecidableRel q.le] : List A → Nat → List A
Belay.Relational.Order.Peers.perm {A : Type} (q : Order.Ranking A) [DecidableRel q.le] (xs : List A) (n : Nat) :
  (Order.Peers.mix q xs n).Perm xs
Belay.Relational.Order.Peers.base {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A) :
  Order.Layout r BelayFoundations.Order.free []
Belay.Relational.Order.Peers.bound {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A) : Nat
Belay.Relational.Order.Peers.arrange {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A) (n : Nat) :
  Order.Layout r BelayFoundations.Order.free []
```

## BelayRelational.Order.Laws

```text
Belay.Relational.Order.structural {A : Type} (le : A → A → Bool) (xs : List A) : List A
Belay.Relational.Order.structural_eq {A : Type} (le : A → A → Bool)
  (trans : ∀ (a b c : A), le a b = true → le b c = true → le a c = true)
  (total : ∀ (a b : A), (le a b || le b a) = true) (xs : List A) : Order.structural le xs = xs.mergeSort le
Belay.Relational.Order.realize_compute {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A)
  (xs : List (BelayFoundations.Occurrence I A)) (h : xs.Perm r.occurrences) :
  (Order.realize q r xs h).view.occurrences = Order.structural (fun x y => decide (q.le x.value y.value)) xs
Belay.Relational.Order.Peers.sorted {A : Type} (q : Order.Ranking A) [DecidableRel q.le] (xs : List A)
  (h : Order.Sorted q xs) (n : Nat) : Order.Sorted q (Order.Peers.mix q xs n)
Belay.Relational.Order.Peers.complete {A : Type} (q : Order.Ranking A) [DecidableRel q.le] (xs ys : List A)
  (h : ys.Perm xs) (s : Order.Sorted q ys) : ∃ n, n < Order.Peers.ways q xs ∧ Order.Peers.mix q xs n = ys
Belay.Relational.Order.Peers.arrange_view {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A)
  (n : Nat) :
  (Order.Peers.arrange q r n).view.occurrences =
    Order.Peers.mix (q.onKey BelayFoundations.Occurrence.value) (Order.Peers.base q r).view.occurrences n
Belay.Relational.Order.Peers.legal {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A) (n : Nat) :
  (Order.Peers.arrange q r n).view.occurrences.Perm r.occurrences ∧
    Order.Sorted q (List.map BelayFoundations.Occurrence.value (Order.Peers.arrange q r n).view.occurrences)
Belay.Relational.Order.Peers.arrange_iff {A I : Type} (q : Order.Ranking A) [DecidableRel q.le] (r : Family I A)
  (ys : List (BelayFoundations.Occurrence I A)) :
  (∃ n, n < Order.Peers.bound q r ∧ (Order.Peers.arrange q r n).view.occurrences = ys) ↔
    ys.Perm r.occurrences ∧ Order.Sorted q (List.map BelayFoundations.Occurrence.value ys)
```
