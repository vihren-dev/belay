import BelayFoundations.Search

set_option doc.verso true

/-! Keep validated evidence attached to a whole prefix. Restart only after
proving that some assignment satisfies the stronger constraints. -/
namespace BelayFoundations.Search
open Exec

/-- Decide whether one restricted history still has support. For example,
after fixing a clock, keep uncertainty over matching internal decisions.
Use the unknown case whenever no support proof is available. -/
inductive Restriction {I : Interface} (ok : World I → Prop) (h : Hist I) where
  /-- A valid world satisfies all constraints, including the latest reading. -/
  | consistent (support : Sat ok h)
  /-- No valid world satisfies all constraints. -/
  | inconsistent (empty : ¬ Sat ok h)
  /-- The indexed history still needs a decision. No witness is certified. -/
  | unknown

variable {I : Interface} {ok : World I → Prop} {A : Type}

/-- Check every world when the declared domain is finite. Use this only
for claims about membership in that exact list, never an incomplete sample. -/
def restrictFinite [∀ q, DecidableEq (I.A q)] (ws : List (World I)) (h : Hist I) :
    Restriction (fun w => w ∈ ws) h :=
  if found : ws.any (fun w => matchesPath w h) then
    .consistent (by simpa [Sat, matchesPath_iff] using found)
  else
    .inconsistent (by simpa [Sat, matchesPath_iff] using found)

/-- Pair a validated reading with the original history. An unknown result keeps
the constrained history and original program available for a later retry.
A malformed reading is rejected before the decision procedure runs. -/
inductive Update {I : Interface} (ok : World I → Prop) {A : Type}
    (p : Program I A) (prior : Hist I) where
  /-- Leave the prior untouched, for example on a wrong session identifier. -/
  | malformed
  /-- A well-formed answer can still contradict previous evidence. -/
  | accepted (entry : (q : I.Q) × I.A q) (decision : Restriction ok (entry :: prior))

/-- Apply the result of a typed validator to the whole prefix. Pass the original
program, including any earlier branches and gaps, so a retry can reconsider them. -/
def restrict (p : Program I A) (prior : Hist I)
    (validated : Option ((q : I.Q) × I.A q)) (check : (h : Hist I) → Restriction ok h) :
    Update ok p prior :=
  match validated with
  | none => .malformed
  | some entry => .accepted entry (check (entry :: prior))

namespace Update
variable {p : Program I A} {prior : Hist I}

/-- The exact constraints to use on retry. A rejected input adds no constraint. -/
def history : Update ok p prior → Hist I
  | .malformed => prior
  | .accepted entry _ => entry :: prior

/-- Only supported extensions start new work. Rebuild from the original program,
so neither completed answers nor previously blocked paths bypass the new facts.
On no result, inspect the update for rejection, contradiction or unresolved support. -/
def restart? : Update ok p prior → Option (Work ok A)
  | .accepted entry (.consistent sat) => some (start p (entry :: prior) sat)
  | .malformed => none
  | .accepted _ (.inconsistent _) => none
  | .accepted _ .unknown => none

/-- For every update that restarts, every valid world and any finder budget,
the new frontier represents an outcome exactly when the world agrees with all
updated constraints and the original program yields that outcome. Split the
decision, then use initial coverage and preservation through advancement. -/
theorem restart_exact (u : Update ok p prior) {s : Work ok A} (h : u.restart? = some s)
    (f : Finder ok) (n : Nat) (w : World I) (hw : ok w) (o : End A) :
    represents (advance f n s) w o ↔ Agrees u.history w ∧ run w p = o := by
  rw [exact_at _ _ _ hw]
  cases u with
  | malformed => cases h
  | accepted entry decision =>
    cases decision with
    | unknown | inconsistent => cases h
    | consistent sat =>
      cases h
      exact initial p _ sat w o

end Update

/-- Look up a known answer with proof that every world agreeing with the
history must give it. Unrecorded questions remain unanswered. -/
private def known [DecidableEq I.Q] (q : I.Q) :
    (h : Hist I) → Option {a : I.A q // ∀ w : World I, Agrees h w → w q = a}
  | [] => none
  | ⟨k, a⟩ :: rest =>
    if eq : k = q then
      some ⟨eq ▸ a, by subst k; exact fun _ h => (agrees_cons.mp h).1⟩
    else
      (known q rest).map fun found =>
        ⟨found.val, fun w h => found.property w (agrees_cons.mp h).2⟩

/-- An evidence-only finder, useful for an unbounded clock. A recorded
question has exactly one supported answer on a satisfiable path. Other
questions block. Add a reading to the history or supply a finder
that can enumerate the possible answers. -/
def fromEvidence [DecidableEq I.Q] : Finder ok where
  next h q :=
    match known q h with
    | some ans => .ok [ans.val]
    | none => .error (.blocked "No recorded answer. Add a reading for this question or use another finder.")
  exact := by
    intro h q xs sat eq a
    split at eq
    · rename_i ans _
      cases eq
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        obtain ⟨w, hw, ag⟩ := sat
        exact ⟨w, hw, ag, ans.property w ag⟩
      · rintro ⟨w, _, ag, rfl⟩
        exact ans.property w ag
    · cases eq

end BelayFoundations.Search
