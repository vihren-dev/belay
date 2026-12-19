module
public import Q.Defs
import all Q.Defs
/-- A law file of the same concept: `import all` gives it the body of `Q.triple`. -/
public theorem Q.triple_eq (n : Nat) : Q.triple n = 3 * n := by exact rfl
public theorem Q.triple_two : Q.triple 2 = 6 := by decide
