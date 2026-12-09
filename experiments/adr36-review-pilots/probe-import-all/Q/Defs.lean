module
/-- Body not exposed: an importer sees only the signature. -/
public def Q.triple (n : Nat) : Nat := 3 * n + 0
/-- Body exposed: importers can unfold it. -/
@[expose] public def Q.double (n : Nat) : Nat := n + n + 0
