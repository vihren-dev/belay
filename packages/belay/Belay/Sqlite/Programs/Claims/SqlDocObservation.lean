import Belay.Sqlite.Programs.Scripts.Run

set_option doc.verso true

/-! Observations for checked SQL documentation. Text compares the headerless cell display;
typed expectations retain storage classes, statement boundaries and change counts. -/

namespace Belay.Sqlite.SqlDoc

/-- The observation a checked example promises. Choose the complete output list when result
types, empty result sets, statement boundaries or write counts matter. -/
inductive Expectation where
  /-- Rows in statement order, cells separated by {lit}` | ` and rows by newlines.
  This display preserves cell contents but can identify different typed outputs. -/
  | text (expected : String)
  /-- The complete output list, including every alternative of {name}`Output.oneOf`. -/
  | outputs (expected : List Output)

/-- Why an ordinary checked observation fails. Statement positions are zero-based.
SQL failures and restrictions stay distinct so a caller can handle expected SQL failures. -/
inductive Failure where
  /-- An executed statement returned an SQL error, which normal expectations reject. -/
  | sqlError (index code : Nat)
  /-- A statement is outside the model's described behavior. -/
  | unmodeled (index : Nat) (reason : String)
  /-- A caller supplied an empty alternatives list, which an actual modeled run never gives. -/
  | noAlternatives (index : Nat)
  /-- A statement gives {name}`Model.Output.permitted`, which does not list the results that SQLite
  may give, so a text expectation cannot be compared with each of them. -/
  | textNotListed (index : Nat)
  /-- One permitted rendered result differs from the expected text. -/
  | textMismatch (expected actual : String)
  /-- The complete actual outputs differ from the typed expectation. -/
  | outputsMismatch (expected actual : List Output)
  deriving Repr

/-- A diagnostic that names a recovery action for failed inputs and retains mismatching text or
full typed output. Text is quoted to make leading/trailing spaces, blank lines and embedded
newlines visible. -/
def Failure.message : Failure → String
  | .sqlError index code =>
    s!"SQL statement {index + 1} failed with result code {code}. Correct the statement before checking this expectation."
  | .unmodeled index reason =>
    s!"SQL statement {index + 1} is unmodeled: {reason}. Use SQL and environment inputs that the model describes."
  | .noAlternatives index =>
    s!"SQL statement {index + 1} has no permitted result. Supply at least one permitted result."
  | .textNotListed index =>
    s!"SQL statement {index + 1} has results that the model does not list, so the text " ++
      "cannot be checked against each of them. Use a typed output expectation."
  | .textMismatch expected actual =>
    s!"SQL result mismatch\nexpected text: {repr expected}\nactual text: {repr actual}"
  | .outputsMismatch expected actual =>
    s!"SQL output mismatch\nexpected outputs: {repr expected}\nactual outputs: {repr actual}"

/-- Check that every output is a successful modeled observation. Errors, restrictions and
empty alternative lists fail at their first statement. An output {name}`Model.Output.permitted`
is a successful modeled observation. An empty output list succeeds. -/
def validateOutputs (outputs : List Output) : Except Failure Unit := do
  for (output, index) in outputs.zipIdx do
    match output with
    | .error code => throw (.sqlError index code)
    | .unmodeled reason => throw (.unmodeled index reason)
    | .oneOf [] => throw (.noAlternatives index)
    | .rows _ | .done _ | .oneOf (_ :: _) | .permitted _ => pure ()

/-- Render each row without headers, padding or trimming. Keep an empty row as an empty
line, which differs from no rows when another statement contributes text. -/
def rowLines (rows : List (List Value)) : List String :=
  rows.map fun row => " | ".intercalate (row.map Belay.Sqlite.Model.Value.cellText)

/-- Every permitted text observation of the complete output list. This takes every choice
of rows at each {name}`Output.oneOf`, preserves statement order, and omits successful write
counts. Each ranked result shows its rows in the order of its sample ({name}`Model.sampleRows`): the
groups in order, each group sorted. It rejects the same failures as {name}`validateOutputs`, and
an output {name}`Model.Output.permitted`, whose results are not listed
({name}`Failure.textNotListed`). For no outputs it gives one empty observation. Only the final join
removes result-set boundaries; cell text is intact. -/
def renderedAlternatives (outputs : List Output) : Except Failure (List String) := do
  validateOutputs outputs
  for (output, index) in outputs.zipIdx do
    if output matches .permitted _ then throw (.textNotListed index)
  let mut alternatives : List (List String) := [[]]
  for output in outputs do
    let rows := match output with
      | .rows result => [rowLines (Model.sampleRows result)]
      | .oneOf results => results.map (rowLines ∘ Model.sampleRows)
      | .done _ | .error _ | .unmodeled _ | .permitted _ => [[]]
    alternatives := alternatives.flatMap fun earlier => rows.map (earlier ++ ·)
  return alternatives.map ("\n".intercalate ·)

/-- Check explicit observations against an expectation. Text succeeds exactly when every
permitted rendered result equals the expected text; typed checking compares the complete
list, so it accepts an output {name}`Model.Output.permitted` that the expectation contains. Text
rejects such an output. Both modes reject SQL errors, restrictions and empty alternative lists, even
when the typed expectation contains the same failing constructor. -/
def checkOutputs (expectation : Expectation) (outputs : List Output) : Except Failure Unit := do
  match expectation with
  | .text expected =>
    for actual in ← renderedAlternatives outputs do
      if actual != expected then throw (.textMismatch expected actual)
  | .outputs expected =>
    validateOutputs outputs
    if outputs != expected then throw (.outputsMismatch expected outputs)

end Belay.Sqlite.SqlDoc
