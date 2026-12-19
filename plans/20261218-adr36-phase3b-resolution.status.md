# ADR 0036 Phase 3b. Resolution status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-resolution.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Expressions](20261218-adr36-phase3b-expressions.status.md).

## Progress

Resolution now has 82 grouped modules in place of 334 source
modules. Exec and the two attribute registrations remain separate.
The largest file is QueryAssemblyLaws with 295 code lines measured
by scc 3.7.0.

View column resolution depends on write types. Statement resolution
uses those view columns. Keeping the type declarations separate
from the later write operations avoids an import cycle.

The structural consumer needs the statement control equations.
StatementControlLaws supplies them without pulling the trace
attribute registration into the prelude-only import closure.
Lake shake suggested an internal Std import in TracedLaws. The
boundary in ADR 0006 excludes it.

## Focused checks

The checks cover the concept graph, package imports, model examples,
documentation links, the neutral structural consumer, the function
catalog and the restriction registry. The registry test reads the
inductive declaration and registry from the same file.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-resolution-preservation.json) records
the Expressions tip at `85d52894`. Nix preserved all 15,236 model
and example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 1,315 selected modules.

## Review

The review against Expressions found three stale references. The
import list in ADR 0006 now names all seven proof modules and the
three registration modules. ADR 0035 and the SELECT automation
source map now identify the modules that own the declarations.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
