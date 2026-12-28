# Belay Foundations v1.1 • 2026-12-28

Status: ACTIVE. The owner requested F1 through F10 of the Foundations
specification as a stack of pull requests. The stack adds an independent
Lean package for the execution and verification of programs with uncertain inputs.
It preserves the existing SQLite packages, judgments and workflows.

The package must let a client use one finite handler for concrete execution,
interactive observations, exact or interrupted search, and Lean proofs.
Execution stays deterministic at each world and initial state. The client
declares admissible origins and external facts. Preserve origin coverage,
gaps and correlations across replay. Separate input occurrences from
internal choices. Preserve the supply on rollback. Distinguish incomplete
coverage, contradictory evidence and modeled failures.

Public imports must follow the 25-root allowlist. Include pure mathematical
models, deferred collections, scope-aware reasoning, manual and optional
automated proofs, and independent client targets. Verify runtime evidence
before publishing a verdict. The Linux host must enforce time and memory
limits and recover from failed workers. Keep pure modules portable.

The acceptance suite covers A1 through A11 including the A2 and A7
subsections. Require the warehouse and cards histories to agree with
independent enumeration. Check false claims and every interruption boundary
of the small search. Exercise the original coverage counterexamples,
the trust audit and the worker failure cases. Keep test timeouts explicit.
The status file records the applicable specification, tests and progress.
