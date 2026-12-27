import Belay.Core.Symbolic

set_option doc.verso true

/-! Check {name}`Belay.Core.Symbolic.History.advance` on two states with
the same reply, then drop the state that would match the next call.
{name}`Belay.Core.Symbolic.Coverage.after` must preserve the prior gap. -/

namespace Belay.Core.Symbolic
open History

/-- Both branches reply with zero. Only one state is retained. -/
private def actual (_ : Unit) (_ : Unit) : ND (Nat × Bool) := fun x => x.1 = 0

/-- A direct observation proof can cover the reply despite losing a successor. -/
private def found (_ : Unit) : ND (Nat × Bool) := fun x => x = (0, false)

/-- Both states can follow the same reply but only false is retained.
Proof sketch: false witnesses the only reply. Each retained state also
belongs to the original response pair. -/
private theorem splitCoverage :
    History (fun i => (pure () : ND Unit) >>= fun s => replies (actual i s))
      ((pure () : ND Unit) >>= fun s => replies (found s)) true ∧
    History (fun i => (pure () : ND Unit) >>= fun s => matching (actual i s) 0)
      ((pure () : ND Unit) >>= fun s => matching (found s) 0) false := by
  apply (History.start (E := Unit) (pure () : ND Unit)).advance
    (step := actual) (found := found) 0 ⟨true, false⟩
  · intro s _
    constructor
    · rintro i x ⟨b, eq⟩
      exact ⟨b, congrArg Prod.fst eq⟩
    · rintro _ i x ⟨_, hx⟩
      exact ⟨false, Prod.ext hx rfl⟩
  · intro s _
    exact ⟨fun _ _ _ => rfl, by simp⟩

/-- The dropped state is possible in the original history but absent
from the retained prefix. Proof sketch: exhibit the initial state and
use the second projection to exclude the retained pair. -/
example :
    ((pure () : ND Unit) >>= fun s => matching (actual () s) 0) true ∧
    ¬ ((pure () : ND Unit) >>= fun s => matching (found s) 0) true := by
  refine ⟨⟨(), rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, eq⟩
  have bad : true = false := congrArg Prod.snd eq
  contradiction

#guard (Coverage.after ⟨true, true⟩ false) == ⟨false, false⟩
#guard ((({} : Evidence Bool).record true false).conformance
  (Coverage.after ⟨true, true⟩ false)) == .undecided
#guard ((({} : Evidence Bool).record true false).uniqueness
  (Coverage.after ⟨true, true⟩ false)) == .undecided

/-- Check {name}`Selection.collect` with repeated answers, a mismatch
between them and a state limit smaller than the number of matches. -/
private def sample (limit : Option Nat) : Selection Nat String :=
  Selection.collect 1 [(1, "Alice"), (2, "Bob"), (1, "Carol")] limit

#guard (sample none).retained.reverse == ["Alice", "Carol"]
#guard (sample (some 1)).retained == ["Alice"]
#guard (sample (some 1)).coverage ⟨true, true⟩ == ⟨true, false⟩
#guard (sample (some 1)).evidence.uniqueness ⟨true, false⟩ == .multiple
#guard (sample (some 0)).retained.isEmpty
#guard (sample (some 0)).evidence.conformance ⟨true, false⟩ == .permitted
#guard (sample (some 2)).coverage ⟨false, true⟩ == ⟨false, true⟩
#guard (Selection.collect 1 [(2, "Bob")] (some 0)).dropped == false

/-- For {name}`Representatives.correct`, observations zero and one stand
for arbitrarily many possible replies when the requested reply is one.
Proof sketch: both selected pairs are possible and one has its matching
successor. The first coordinates suffice to witness diversity. -/
example : (Selection.collect 1 [(0, false), (1, true)]).Correct
    (1 : Nat) (fun p => p.2 = decide (p.1 ≠ 0)) := by
  apply Representatives.correct _ (Selection.collect_correct _ _ _)
  constructor
  · intro p hit
    simp at hit
    rcases hit with rfl | rfl <;> decide
  · intro s hs
    simp at hs
    simp [hs]
  · intro _ _
    exact .inr ⟨0, 1, ⟨false, by simp⟩, ⟨true, by simp⟩, by decide⟩

end Belay.Core.Symbolic

namespace Belay.Core.Symbolic

/-- In {name}`Selection.denote`, keeping a single slot retains both concrete orders behind the
reply. Proof sketch: each Boolean belongs to the same retained slot. -/
example (b : Bool) : (Selection.collect 0 [(0, ())] (some 1)).denote
    (fun _ _ => True) b := by
  exact ⟨(), by decide, trivial⟩

/-- Check the inhabitedness premise of {name}`Selection.replies_expand`.
An empty slot loses its reply under {name}`Selection.expand`.
Proof sketch: expansion would require an inhabitant of the empty relation. -/
example : ¬History.replies (Selection.expand (fun _ : Unit => fun _ : Bool => False)
    (fun _ : Nat × Unit => True)) 0 := by
  simp [History.replies, Selection.expand]

end Belay.Core.Symbolic

namespace Belay.Core.Symbolic

/-- Exercise {name}`Selection.check_slots`. Two slots issue the same reply but have different futures. A
storage limit loses one future even though the reply is unique.
Proof sketch: use a singleton interpretation at each Boolean slot,
identity transitions and both initial possibilities. -/
example :
    let slots := [false, true]
    let decode := fun c s : Bool => s = c
    let original := Selection.frontier slots decode
    let search := fun b : Bool => [(0, b)]
    let acc := Selection.collect 0 (slots.flatMap search) (some 1)
    acc.evidence.Valid 0 (acc.coverage ⟨true, true⟩)
      (fun _ : Unit => original >>= fun s => History.replies (pure (0, s))) ∧
    History (fun _ : Unit => original >>= fun s => History.matching (pure (0, s)) 0)
      (Selection.frontier acc.retained decode) false := by
  intro slots decode original search acc
  apply Selection.check_slots (E := Unit) (before := decode) (decode := decode)
    inferInstance (History.start original) (fun _ s => pure (0, s)) search
    (fun c p => p ∈ search c) 0 (some 1) ⟨true, true⟩
  · exact fun _ _ => Representatives.refl _ _
  · exact fun _ _ _ d _ => ⟨d, rfl⟩
  · intro c _
    constructor
    · rintro _ a ⟨_, d, mem, _⟩
      exact ⟨c, rfl, d, List.mem_singleton.mp mem⟩
    · rintro _ _ a ⟨s, hs, d, hit⟩
      change s = c at hs
      subst s
      exact ⟨d, d, List.mem_singleton.mpr hit, rfl⟩
  · intro c _
    constructor
    · rintro _ t ⟨d, mem, ht⟩
      change t = d at ht
      subst t
      exact ⟨c, rfl, List.mem_singleton.mp mem⟩
    · rintro _ _ t ⟨s, hs, hit⟩
      change s = c at hs
      subst s
      exact ⟨t, List.mem_singleton.mpr hit, rfl⟩

end Belay.Core.Symbolic

namespace Belay.Core.Symbolic

/-- Check {name}`Representatives.map_list` when the request lies outside
the image of the response tag. Proof sketch: a present value cannot
equal the missing tag, and the encoding is injective. -/
example (pairs : List (Nat × Bool)) :
    Representatives none (fun p => p ∈ pairs.map fun z => (some z.1, z.2))
      ((fun p : Nat × Bool => (some p.1, p.2)) <$> (fun p => p ∈ pairs : ND (Nat × Bool))) :=
  (Representatives.refl 0 (fun p => p ∈ pairs)).map_list some id
    (fun _ _ h => Option.some.inj h) (by simp)

end Belay.Core.Symbolic
