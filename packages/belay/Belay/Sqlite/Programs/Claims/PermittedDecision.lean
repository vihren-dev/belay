import Belay.Sqlite.Model.Shared.Execution.Output

set_option doc.verso true

namespace Belay.Sqlite

/-- The decision of a condition about the results that an {name}`Model.Output.permitted` permits
(ADR 0035 D9). These results are not listed, so the decision is classical: {lit}`decide` cannot
evaluate it, and the compiler does not compile it. The decisions of programs use it at such an
output, so that a failed {lit}`decide` names it. Prove such a condition by hand over the predicate
of permitted results, or use the compiled checks, which give false at such an output. -/
noncomputable def PermittedResults.decideClassically (condition : Prop) : Decidable condition :=
  Classical.propDecidable condition

end Belay.Sqlite
