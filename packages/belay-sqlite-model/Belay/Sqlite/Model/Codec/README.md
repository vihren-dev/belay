# Model codecs

The model's data codecs and closed Lean term encoders live in this directory.

- `Values.lean` encodes values and rows.
- `SyntaxJson.lean` encodes statement syntax.
- `Resolution.lean` encodes catalogs and resolved statements.
- `Preparation.lean` encodes preparation errors and restrictions.
- `ExecutionMessages.lean` and `FunctionMessage.lean` describe execution errors.
- `JsonFunction.lean` builds Lean terms for resolved JSON function names.

The conformance package's case and observation records are in
`packages/verifier-conformance/VerifierConformance/Json.lean`.
