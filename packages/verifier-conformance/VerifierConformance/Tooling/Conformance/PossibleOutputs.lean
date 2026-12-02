import VerifierConformance.Tooling.Conformance.Outputs
import Belay.Sqlite.Model.Programs.Scripts.PossibleOutput
import Belay.Sqlite.Model.Bags.Permits

set_option doc.verso true

/-! The results that SQLite may give for a statement's query (ADR 0018, D6, ADR 0034) in the
comparison of outputs: one of the model's ranked results ({lit}`Query.possibleResults`) must
permit the rows that SQLite gave, in their order. -/

namespace Belay.Sqlite.Model.Conformance

/-- Whether one of the model's ranked results permits the rows that SQLite gave, in their order
({name}`Bags.Ranked.permits`), when the model gives results ({name}`possibleOutput`); true for a
statement without them. Each group of a result is a bag, so the native rows of a tie group can
come in any order. For example, the result {lit}`[{ada, bob}]` permits {lit}`[bob, ada]`. -/
def NativeOutput.fits (native : NativeOutput) (possible : Option (List (Bags.Ranked ResultRow))) : Bool :=
  possible.all (·.any (·.permits native.result.rows))

end Belay.Sqlite.Model.Conformance
