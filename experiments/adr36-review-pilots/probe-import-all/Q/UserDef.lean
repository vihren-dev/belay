module
public import Q.Defs
/-- A definition of a later concept that calls `Q.triple`. -/
@[expose] public def Q.next (n : Nat) : Nat := Q.triple n + 1
