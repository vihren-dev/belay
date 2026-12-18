module -- shake: keep-all

public import VerifierConformance.Case
public import VerifierConformance.Classify
public import VerifierConformance.ClockClassify
public import VerifierConformance.ColumnNative
public import VerifierConformance.ForeignKeyPredictTables
public import VerifierConformance.Json
public import VerifierConformance.Native
public import VerifierConformance.Outputs
public import VerifierConformance.Pass
public import VerifierConformance.PassLaws
public import VerifierConformance.PossibleOutputs
public import VerifierConformance.Predict
public import VerifierConformance.PredictTables
public import VerifierConformance.PreparationPredict
public import VerifierConformance.RunPass
public import VerifierConformance.RunPassLaws
public import VerifierConformance.ScriptJson
public import VerifierConformance.ScriptRunPass
public import VerifierConformance.Trace
public import VerifierConformance.ViewObservation

public section

/-! The flat conformance package compares the model with native SQLite. The main classifier uses
only the executable model facade; this root also exposes transport and proof helpers. -/
