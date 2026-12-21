# ADR 0036 Phase 3b. Execution status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3b-execution.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
and [Mutation](20261218-adr36-phase3b-mutation.status.md).

## Progress

Checked candidate State groups against the Execution import graph.
Kept Connection apart from SqlState to avoid a cycle through
the script transitions in ScriptExecution.

Combined 277 modules into 110 files. Exec and StepRuleAttr remain
separate. BodyConformanceLaws contains the proofs and all four
axiom reports, so the kernel test compiles that file once. The
structural consumer imports this same module. The grouping keeps
compiler attribute imports out of the consumer's dependencies.

## Checks

The verification scope includes the Execution build, Lake shake,
the concept graph, package imports, model examples, source links
and the coverage site test in tests/test_execution_instrumentation.py.

## Preservation

The [manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3b-execution-preservation.json) records
the Mutation tip at `b8a4b4d2`. Nix preserved all 15,236 model and
example declarations without exceptions. The Nix documentation
inventory checked all 7,762 authored entries. The dependency
report loaded all 853 selected modules.

## Review

The review against Mutation found a duplicate key in the coverage
instrumentation. One entry now lists all three functions that
moved to StepSemantics. The regression test checks all seven selected
functions and the 30 match arms in the instrumented copy. The guide
identifies the single module with all four axiom reports. This record
separates the check scope from Nix results.

The Nix conformanceCoverage build compiled the instrumented runner.
Its coverage-sites.json contains 30 match arms, including 18 in step.

## Conformance source boundaries

Two bundled conformance checks copied unrelated declarations from
the merged files. The source selector now takes the original groups
by declaration boundaries. Both checks reuse the model's Output and
SqlState types. The source-boundary tests check missing anchors and
changes to declaration comments. The model and the injected changes
are unchanged.

## Verification

All 1,625 tests in the 26 Nix suites passed. The verdict over 62
frozen corpora recorded 5,824 agreements, 2,102 unsupported cases and
no disagreements. All 56 scheduled checks and 103 host Nix tests passed.
