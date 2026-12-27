module

public import Belay.Core.Symbolic.Compact

public section

set_option doc.verso true

/-! Connect a list of compact input states to the original history.
The search and its proofs can reason about each input separately. -/

namespace Belay.Core.Symbolic.Selection

variable {E A C D S : Type}

/-- Combine the slots into one state predicate so the next step can
reason about the history without knowing how states were grouped. -/
@[expose] def frontier (slots : List C) (decode : C → ND S) : ND S :=
  fun s => ∃ c, c ∈ slots ∧ decode c s

/-- For any slots and interpretation, assume {name}`History` for their
{name}`frontier` relative to the original input. For each slot assume
{name}`History` for local results relative to applying {lit}`step` to
its decoded states. Then every combined result comes from applying
{lit}`step` to the original input at every completion. The converse
holds when both coverage flags hold. Either false flag removes the
reverse requirement. Empty slots impose no local or forward obligations.
Proof sketch: in each direction recover a slot witnessing the concrete
input state and then transport the output for that same slot. -/
theorem chain {original : E → ND S} {decode : C → ND S} {slots : List C}
    {prior complete : Bool} {step : E → S → ND A} {found : C → ND A}
    (h : History original (frontier slots decode) prior)
    (each : ∀ c ∈ slots, History (fun i => decode c >>= step i) (found c) complete) :
    History (fun i => original i >>= step i)
      ((fun c => c ∈ slots : ND C) >>= found) (prior && complete) := by
  constructor
  · rintro i a ⟨c, mem, hit⟩
    obtain ⟨s, hs, result⟩ := (each c mem).sound i _ hit
    exact ⟨s, h.sound i _ ⟨c, mem, hs⟩, result⟩
  · rintro ok i a ⟨s, hs, result⟩
    obtain ⟨before, after⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨c, mem, rep⟩ := h.full before i s hs
    exact ⟨c, mem, (each c mem).full after i a ⟨s, rep, result⟩⟩

/-- For any list of slots, if each local list represents the
corresponding relation via {name}`Representatives` for the same
requested reply, {name}`collect` on the concatenation gives a
{name}`Correct` selection for the union of relations at every
retention limit. No slot uniqueness or equality test is needed.
Proof sketch: relate flatMap to relational bind by membership,
then apply the union and selection laws for representatives. -/
theorem collect_slots [DecidableEq A] (slots : List C)
    (search : C → List (A × D)) (runs : C → ND (A × D))
    (wanted : A) (limit : Option Nat)
    (each : ∀ c ∈ slots, Representatives wanted (fun p => p ∈ search c) (runs c)) :
    (collect wanted (slots.flatMap search) limit).Correct wanted
      ((fun c => c ∈ slots : ND C) >>= runs) := by
  have rep := Representatives.bind (fun c => c ∈ slots : ND C)
    (selected := fun c p => p ∈ search c) each
  apply rep.correct
  have eq : ((fun c => c ∈ slots : ND C) >>= fun c => (fun p => p ∈ search c : ND (A × D)) : ND (A × D)) =
      fun p => p ∈ slots.flatMap search := by
    funext p
    exact propext List.mem_flatMap.symm
  rw [eq]
  exact collect_correct _ _ _

/-- For an inhabited completion type, allow different representations for
input and successor slots. For example, an input can include an assigned
search allowance that the successor discards. Start from a valid history and
assume each local search gives representatives of compact executions
with inhabited successor slots. Require separate history guarantees
for replies and matching successors at each input. For every requested reply and retention
limit, including zero, {name}`collect` on the concatenation guarantees

* {name}`Evidence.Valid` for the requested reply against all original
  executions. Exhaustive replies require both incoming coverage and
  {lit}`cov.observations`.
* {name}`History` for the new {name}`frontier` of retained slots against
  the original matching successors. Reverse inclusion requires incoming
  coverage, {lit}`cov.successors` and no dropped match.

Both guarantees require sound witnesses even without coverage. Empty
sets need no witnesses in their respective direction of inclusion.

Proof sketch: combine the local searches, then use the history of the
input twice, once for each projection. Union commutes with expansion
by exchanging the slot and state witnesses. -/
theorem check_slots [DecidableEq A] {original : E → ND S}
    {before : C → ND S} {decode : D → ND S} {slots : List C} {prior : Bool}
    (inputs : Nonempty E) (h : History original (frontier slots before) prior)
    (step : E → S → ND (A × S)) (search : C → List (A × D))
    (runs : C → ND (A × D)) (wanted : A) (limit : Option Nat) (cov : Coverage)
    (each : ∀ c ∈ slots, Representatives wanted (fun p => p ∈ search c) (runs c))
    (live : ∀ c ∈ slots, ∀ a d, runs c (a, d) → ∃ s, decode d s)
    (outputs : ∀ c ∈ slots, History (fun i => before c >>= fun s => History.replies (step i s))
      (History.replies (expand decode (runs c))) cov.observations)
    (states : ∀ c ∈ slots, History
      (fun i => before c >>= fun s => History.matching (step i s) wanted)
      (History.matching (expand decode (runs c)) wanted) cov.successors) :
    let acc := collect wanted (slots.flatMap search) limit
    let flags := acc.coverage (cov.after prior)
    acc.evidence.Valid wanted flags (fun i => original i >>= fun s => History.replies (step i s)) ∧
    History (fun i => original i >>= fun s => History.matching (step i s) wanted)
      (frontier acc.retained decode) flags.successors := by
  have obs := chain h (step := fun i s => History.replies (step i s))
    (found := fun c => History.replies (expand decode (runs c))) outputs
  have next := chain h (step := fun i s => History.matching (step i s) wanted)
    (found := fun c => History.matching (expand decode (runs c)) wanted) states
  have correct := collect_slots slots search runs wanted limit each
  have valid := correct.compact (possible := fun i => original i >>= step i)
    (prior := cov.after prior) (decode := decode) inputs
  have reply_bind {I T : Type} (src : ND I) (k : I → ND (A × T)) :
      History.replies (src >>= k) = (src >>= fun i => History.replies (k i)) := by
    funext a
    apply propext
    constructor
    · rintro ⟨s, i, mem, hit⟩
      exact ⟨i, mem, s, hit⟩
    · rintro ⟨i, mem, s, hit⟩
      exact ⟨s, i, mem, hit⟩
  have expand_bind (src : ND C) :
      expand decode (src >>= runs) = (src >>= fun c => expand decode (runs c)) := by
    funext p
    apply propext
    constructor
    · rintro ⟨d, ⟨c, mem, hit⟩, hs⟩
      exact ⟨c, mem, d, hit, hs⟩
    · rintro ⟨c, mem, d, hit, hs⟩
      exact ⟨d, ⟨c, mem, hit⟩, hs⟩
  rw [expand_bind (fun c => c ∈ slots)] at valid
  simp only [reply_bind] at valid
  apply valid
  · rintro a d ⟨c, mem, hit⟩
    exact live c mem a d hit
  · rw [reply_bind (fun c => c ∈ slots) (fun c => expand decode (runs c))]
    exact obs
  · exact next

end Belay.Core.Symbolic.Selection
