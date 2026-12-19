# Model codecs

Import `Belay.Sqlite.Model.Codec` to encode values, rows, statements,
catalogs and preparation errors. [Transport.lean](Transport.lean)
defines the JSON instances, term encoders and execution messages.

The conformance package defines its own case and observation records
in `packages/verifier-conformance/VerifierConformance/Json.lean`.
