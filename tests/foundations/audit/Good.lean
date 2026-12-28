import Init

/- A11 positive control. The same theorem and executable definition with no
compiler override must pass both the dependency and runtime checks. -/
private def actual (n : Nat) : Bool := n == 7

def verdict (n : Nat) : Bool := actual n

theorem accepts : verdict 7 = true := rfl
