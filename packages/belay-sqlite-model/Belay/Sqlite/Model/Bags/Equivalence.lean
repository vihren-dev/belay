module

public import Belay.Sqlite.Model.Bags.Ranked

public section

set_option doc.verso true

/-!
# Observational equivalence of queries

An application reads one list of rows per run. Two queries are equivalent when they permit
the same lists. For results without ORDER BY this is equality of the sets of permitted bags.
For one deterministic ranking it is equality of canonical forms. For sets of rankings it is
weaker than equality of the sets of canonical forms.
-/

namespace Belay.Sqlite.Model.Bags
variable {α : Type}

/-- The lists that the application may read from a query's result. -/
def observe (m : ND (Ranked α)) : ND (List α) := m >>= Ranked.arrange

/-- Two queries are equivalent when they permit the same lists. -/
@[expose] def Equivalent (m₁ m₂ : ND (Ranked α)) : Prop := observe m₁ = observe m₂

end Belay.Sqlite.Model.Bags
