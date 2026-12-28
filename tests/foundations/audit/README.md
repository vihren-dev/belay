# Foundations release audit

Run `timeout 300 python3 -B tests/foundations/audit/audit.py` from the
repository root. The command needs Python 3.11+, Lean and Lake on PATH.
It prints the active Lean version and checks it against `lean-toolchain`.
A fresh downstream package contains only the two Lake configurations,
manifests, Lean sources, the toolchain pin and generated consumers. It
has no inherited project artifacts or research paths. Each public root
and the umbrella are imported alone by an individual consumer.

The check reads actual direct imports from Lean's module data, including
private files. The longest matching root determines the policy for a
private file. Cross-root edges go through public modules. The graph must
be acyclic and every transitive dependency must be reachable using the
published allowlist. Core alone is re-exported by the umbrella. The build
also checks the policy against forbidden edges and a private-file cycle.

## Runtime trust

The baseline is Lean 4.36.0, including its kernel, elaborator, compiler,
standard library (Init and Std), runtime, Lake and the local execution
environment. The audit inspects project code and relies on this baseline
to elaborate and compile it faithfully. Host registration, process
control, byte framing, OS and local executables are trusted separately.
A checker must implement the intended proposition and reconstruct its
inputs faithfully. The two example commands are built from the audited
`host/Client.lean`. Apply the audit to additional client modules under
`FoundationTests` before registering their installed builds.

The driver imports all modules and examines elaborated declarations by
owning module, including private helpers, generated matchers, recursive
companions, reconstruction and validation. Every referenced constant
must resolve. The only allowed transitive proof axioms are propext,
Quot.sound and Classical.choice. Project axioms, placeholders, extern,
opaque, implemented_by, unsafe, partial and unreviewed csimp replacements
are rejected. There are no approved project compiler substitutions.
Project compiler-generated IR helpers must resolve to nonexternal code.

Two forms of Lean-generated declarations belong to the compiler baseline.

* Inductive constructor indices may use the generated unsafe object-tag
  reader. Check the owning inductive, exact replacement name, module and
  tag-read body.
* The compiler emits partial recursive companions for total definitions.
  Require a matching safe parent and type in the same module and no
  independent source range. Inspect the companion as well.

The positive fixture must pass. The negative fixture must have an
axiom-free theorem and fail specifically on a private implemented_by
replacement. The fixtures are compiled only in the temporary package.
