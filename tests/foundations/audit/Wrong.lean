import Init

/- A11 negative control. The kernel proves the right theorem about our private
helper, but compiled callers would return false. The runtime audit must reject
the private substitution even though the axiom audit passes. -/
private def wrong (_ : Nat) : Bool := false

@[implemented_by wrong]
private def actual (n : Nat) : Bool := n == 7

def verdict (n : Nat) : Bool := actual n

theorem accepts : verdict 7 = true := rfl
#print axioms accepts
