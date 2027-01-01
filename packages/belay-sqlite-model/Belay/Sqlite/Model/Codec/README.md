# Model codecs

Import `Belay.Sqlite.Model.Codec` to use the domain codecs and the
execution error messages from [Transport.lean](Transport.lean).

To exchange written statements as JSON, use `BelaySqliteDomain.Codec.Syntax`.
For values, rows, catalogs, resolved statements and preparation errors,
use `BelaySqliteDomain.Codec`. Both imports work without the evaluator.

The conformance package defines its own case and observation records
in `packages/verifier-conformance/VerifierConformance/Json.lean`.
