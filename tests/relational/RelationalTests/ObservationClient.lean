import BelayRelational.Observation.Laws
import BelayRelational.Order.Laws
import BelayRelational.Demand.Laws

set_option doc.verso true

/-! Demand, pagination and a small exhaustive execution comparison. -/
namespace ObservationClient
open BelayFoundations Exec Belay.Relational Belay.Relational.Observation

section Pure
variable {J A K : Type} [DecidableEq K]

/-- Count a class via a projected bag, even when whole rows lack equality. -/
def multiplicity (k : A → K) (c : K) :
    Rule (fun r : Family J A => ListModel.bag (r.rows.map k) c)
      (fun r => (Keys.fiber k r c).rows.length) :=
  ⟨id,fun r => by rw [Keys.rows_fiber, Keys.size]; rfl⟩

/-- A page length needs just the input length. -/
def clipped (d n : Nat) :
    Rule (@List.length A) (fun xs => (Order.slice xs d (d+n)).length) :=
  ⟨fun m => min (d+n) m - d, fun xs => (Order.size xs d (d+n)).symm⟩

/-- Existence needs only a count. -/
def existsFromSize (f : A → Nat) : Rule f (fun a => decide (0 < f a)) :=
  ⟨fun m => decide (0 < m), fun _ => rfl⟩

/-- Compose through an arbitrary family and pair two observations of one summary. -/
def stats (k : A → K) (c : K) (d n : Nat) :=
  let rows := fun r : Family J A => (Keys.fiber k r c).rows
  let count := (multiplicity k c).chain ((clipped d n).along rows)
  count.pair (count.chain (existsFromSize (fun r => (Order.slice (rows r) d (d+n)).length)))

/-- Bounded prefix shortcut under the accepted-then-rejected invariant. -/
def bounded (keep : A → Bool) (d n : Nat) :
    Rule (fun p : {p : List A × List A // (∀ a ∈ p.1, keep a) ∧ (∀ a ∈ p.2, ¬ keep a)} =>
        (p.val.1 ++ p.val.2).take (d+n))
      (fun p => (p.val.1.drop d).take n) :=
  ⟨fun xs => (xs.filter keep).drop d,
    fun p => Order.page_blocks keep _ _ p.property.1 p.property.2 d n⟩

/-- A length decoder for the first row would conflate two different singletons. -/
example : ¬ Summary.Enough (@List.length Nat) List.head? := by
  intro h
  have := h [1] [2] rfl
  contradiction

/-- No function from an inhabited summary type to an empty target exists,
even though there are no reachable inputs on which sufficiency could fail. -/
example : let a := fun _ : Empty => ()
          Summary.Enough a id ∧ ¬ Nonempty (Rule a id) := by
  exact ⟨fun s => Empty.elim s, fun ⟨r⟩ => Empty.elim (r.decode ())⟩
end Pure

/-- Three Boolean sites for parent presence, class membership and tie orientation. -/
abbrev Sites : Interface := ⟨Fin 3, fun _ => Bool⟩

/-- Source rows carry a class and a distinguishing payload. -/
abbrev Row := Bool × Bool

/-- The order bit swaps two peers, preserving both occurrences. -/
def input (present key tie : Bool) : Family Nat Row :=
  Family.ofList (if present then [(key,tie),(key,!tie)] else [])

/-- The reference observation counts a page and reports whether it is populated. -/
def target (d n : Nat) (r : Family Nat Row) :=
  let xs := Order.slice (Keys.fiber Prod.fst r true).rows d (d+n)
  (xs.length,decide (0 < xs.length))

/-- Baseline reads every field before applying the reference. -/
def eager (d n : Nat) : Program Sites (Nat × Bool) :=
  .ask 0 fun p => .ask 1 fun k => .ask 2 fun t => .ret (target d n (input p k t))

/-- Ask for class membership only if the parent is present. -/
def weight : Program Sites Nat :=
  .ask 0 fun p => if p then Demand.lower 1 (.pending fun k => if k then 2 else 0)
    else .ret 0

/-- Pages share one summary program. Neither decoder has access to a world. -/
def adaptive (d n : Nat) := (stats (J := Nat) (@Prod.fst Bool Bool) true d n).read weight

/-- Verify the small source-specific adapter independently of the page logic. -/
theorem weight_ok (w : World Sites) :
    run w weight = .value (ListModel.bag
      ((input (w 0) (w 1) (w 2)).rows.map Prod.fst) true) := by
  simp only [weight,run_ask,input,Family.rows_ofList]
  cases w 0 <;> simp only [↓reduceIte, Bool.false_eq_true, Demand.lower_run, Deferred.eval_pending]
  all_goals cases w 1 <;> rfl

/-- Every world and all bounds agree without examining the order answer. -/
theorem agree (d n : Nat) (w : World Sites) : run w (adaptive d n) = run w (eager d n) :=
  (stats (J := Nat) (@Prod.fst Bool Bool) true d n).run_read weight w
    (input (w 0) (w 1) (w 2)) (weight_ok w)

/-- Any prior restriction, even one correlating questions, preserves the outcomes law. -/
theorem possible (ok : World Sites → Prop) (d n : Nat) (o : End (Nat × Bool)) :
    Outcomes ok (adaptive d n) o ↔ Outcomes ok (eager d n) o :=
  transfer ok _ _ (fun w _ => agree d n w) o

/-- A prior stage may fail, or produce bounds that depend on the very same
questions. Keep that stage and its gap reason in both implementations. -/
theorem after_bounds (ok : World Sites → Prop) (bounds : Program Sites (Nat × Nat))
    (o : End (Nat × Bool)) :
    Outcomes ok (bounds.bind fun x => adaptive x.1 x.2) o ↔
    Outcomes ok (bounds.bind fun x => eager x.1 x.2) o :=
  transfer ok _ _ (bind_congr ok bounds _ _ (fun w _ x _ => agree x.1 x.2 w)) o

/-- On equal class counts the first payload can still differ. -/
example : (input true true false).rows.head? ≠ (input true true true).rows.head? := by decide

/-- Test-only counter follows the exact path in a fixed world. -/
def asks {B : Type} (w : World Sites) : Program Sites B → Nat
  | .ret _ | .gap _ => 0
  | .ask q k => 1 + asks w (k (w q))

/-- The adaptive reader suppresses the tie question in every world. -/
example (w : World Sites) (d n : Nat) :
    asks w (adaptive d n) = if w 0 then 2 else 1 := by
  simp only [adaptive, Rule.read, weight, Program.bind, asks]
  cases w 0 <;> rfl

/-- All assignments, with each combination appearing once. -/
def worlds : List (World Sites) := [false,true].flatMap fun p =>
  [false,true].flatMap fun k => [false,true].map fun t =>
    fun i => if i = 0 then p else if i = 1 then k else t

/-- Count actual ask nodes in both executions for a one-row page. -/
def totals := ((worlds.map fun w => asks w (eager 0 1)).sum,
               (worlds.map fun w => asks w (adaptive 0 1)).sum)

#guard totals == (24,12)
end ObservationClient
