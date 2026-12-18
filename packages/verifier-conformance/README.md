# Verifier conformance

This test-only Lean package compares model predictions with observations from native SQLite.
Its executable modules use `Belay.Sqlite.Model.Exec`. JSON transport uses
`Belay.Sqlite.Model.Codec`. The modules in `VerifierConformance/` have a flat layout, and
`VerifierConformance` is the public package facade. `ConformanceRunner` provides the JSON-lines
command-line runner.

`PassLaws` proves that a halting pass records the final outcome and support check.
`RunPassLaws` relates passes that continue after errors to complete executions.
The package facade exports both proof modules. The classifier imports neither.
