# Conformance modules

This flat module set implements the finite comparison between resolved model executions and
observations recorded from native SQLite.

- `Trace`, `ScriptRunPass`, and `ClockClassify` describe model executions and their observations.
- `Native`, `ColumnNative`, `ForeignKeyPredictTables`, `ViewObservation`, `Outputs`, and
  `PossibleOutputs` describe and compare native observations.
- `Pass`, `RunPass`, `Case`, and `Classify` build and classify comparison cases.
- `Json`, `ScriptJson`, `PreparationPredict`, `PredictTables`, and `Predict` handle transport and
  predicted catalog records.
- `PassLaws` and `RunPassLaws` prove agreement with script execution outside the classifier.
