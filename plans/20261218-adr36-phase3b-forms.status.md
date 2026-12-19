# ADR 0036 Phase 3b. Forms status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-forms.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Values](20261218-adr36-phase3b-values.status.md).

## Progress

Grouped the 29 source modules apart from Exec by syntax, resolved forms
and laws. The grouping keeps the executable import graph acyclic.

## Design and focused checks

Forms.Syntax groups statement syntax and its equality procedures.
Forms.Resolved groups catalog-independent expression, query and
statement forms. Forms.FormLaws holds their standalone laws.
Downstream executable callers use Forms.Exec.

The syntax equality instance belongs to Model. It must follow the
expression type and precede the derived statement equality instances.
The Syntax namespace therefore resumes after that instance. FormLaws
groups all Resolved theorems under one namespace.

Declaration comparisons include the Forms facade on both sides to
account for exports from the package root. Focused checks cover the
Lake build, import shake, model examples, package imports, module
dependencies, documentation links and the classifier boundary.
The largest file is Syntax with 341 code lines measured by scc 3.7.0.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-forms-preservation.json) records the
Values tip at `16991ba2`. Nix preserved all 15,236 model and example
declarations without exceptions. The Nix documentation inventory
checked all 7,762 authored entries. The dependency report loaded all
1,668 selected modules.

## PR review

The review found two references to former modules and two incomplete
namespace groupings. The module comments now refer to the declarations
in the same file. Syntax owns integer literal recognition and identifier
rendering. The two remaining qualified theorems now share the existing
namespace blocks in FormLaws.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
