module
public import Q.Laws
public import Q.UserDef
/-- A law of a later concept: it uses the law of `Q.triple`, not the body. -/
public theorem Q.next_eq (n : Nat) : Q.next n = 3 * n + 1 := by
  simp [Q.next, Q.triple_eq]
