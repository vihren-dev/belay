# Verified compiler substitutions

Created 2026-12-23. Active.

ADR 0036 must describe how the compiler can use a faster function while
proofs keep the original definition. The executable proof check must
recognize a global compiler substitution registered in its own executable
module and the proofs it uses. An unrelated proof, a local attribute, or
an attribute added by a consumer must still fail the check. Executable
modules must remain independent of standalone law modules.

The compiled model must specialize integer comparison, bag sampling,
rowid uniqueness and table scans. Each substitution must prove equality
for every input and pass the standard axiom audit. Keep duplicate rowids,
equal sort keys, mixed types and WITHOUT ROWID behavior intact. Registration
must precede the callers that need it. Preserve the concept import rules.

Verify the exporter and classifier with compiled Lean fixtures. Check the
real model, examples, public documentation and frozen verdict. Compare the
combined build with the Lean 4.36 baseline on the same SQL inputs and
verify the observed outcomes. Report costs and limitations separately
from semantic evidence.
