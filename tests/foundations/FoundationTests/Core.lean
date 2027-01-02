import BelayFoundations

set_option doc.verso true

/-! Check {lit}`BelayFoundations.Core` on a dependent read.
Repeated requests to one world must agree. Sequencing with
{name}`BelayFoundations.Exec.Program.bind` must preserve a gap. -/

namespace CoreClient
open BelayFoundations.Exec

/-- Two questions with different answer types. -/
abbrev io : Interface := ⟨Bool, fun b => if b then Nat else Bool⟩

/-- Repeated reads must agree, even when the answer controls a dependent read. -/
def twice : Program io Nat :=
  (Program.query (I := io) false).bind fun b => (Program.query (I := io) false).bind fun c =>
    if (b : Bool) && (c : Bool) then Program.query (I := io) true else .gap "closed"

/-- Check {name}`run` on {name}`twice` without bounding the natural answer. Rewrite both reads in one world. -/
example (w : World io) : run w twice =
    if @Eq Bool (w false) true then End.value (α := Nat) (w true) else .gap "closed" := by
  simp only [twice, run_bind, run_query]
  cases h : (w false : Bool) <;> simp [run_query, run_gap]

/-- Supply a concrete reading in each branch. -/
def readings (flag : Bool) : World io
  | true => (123456 : Nat)
  | false => flag

/-! {name}`run` must return the large dependent answer on success.
{name}`Program.bind` must propagate the gap even with a constant continuation. -/
#guard run (readings true) twice == .value 123456
#guard run (readings false) (twice.bind fun _ => .ret 0) == .gap "closed"

variable (p : Program io Nat) (f g : Nat → Program io Nat)
/-! The {name}`LawfulMonad` instance for {name}`Program` provides both
identity laws and associativity so clients can regroup sequences of reads. -/
example : (pure 5 >>= f) = f 5 := pure_bind _ _
example : (p >>= pure) = p := bind_pure p
example : ((p >>= f) >>= g) = (p >>= fun n => f n >>= g) := bind_assoc p f g
end CoreClient
