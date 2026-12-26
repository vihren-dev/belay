module

public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation

public section

set_option doc.verso true

/-! Index certificates by occurrences so two uses can choose different results. -/

namespace Belay.Sqlite.Model.Resolved

/-- A block certificate and the operator choices for this query's compound terms. -/
abbrev NodeChoices (query : Query) :=
  BlockCertificate × CompoundChoices (compoundOperators ((query.compound.map (·.rest)).getD []))

/-- A certificate for each occurrence in a forest, including each repeated use. -/
@[expose] def Occurrences.Cert : Occurrences → Type
  | .nil => Unit
  | .cons q cs ss => NodeChoices q × cs.Cert × ss.Cert

/-- Choose the default block certificate and input order at every occurrence. -/
def Occurrences.sample : (tree : Occurrences) → tree.Cert
  | .nil => ()
  | .cons _ cs ss => (({}, CompoundChoices.sample _), cs.sample, ss.sample)

/-!
# The kind of a source of a query block

The meaning of one query block covers a query whose sources are no derived source. This section gives
the test of that kind ({lit}`Source.isSubquery`). It has no theorems, so the readiness check can
read it without the laws of the bag of the source rows.
-/

/-- Whether the source is a derived source ({name}`Source.subquery`). -/
def Source.isSubquery : Source → Bool
  | .subquery .. => true
  | .table _ | .rowidTable _ | .initialTable _ | .each .. | .pragma _ => false

end Belay.Sqlite.Model.Resolved
