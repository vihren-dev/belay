# Foundations v2 • 2026-12-31

Status DONE • [Task](20261231-foundations-v2.task.md)

Base 76142ef0. Inputs include the v1.1 semantics and implementation under
packages/belay-foundations/spec and the mixed investigation's Architecture,
Algebra, Completion and Observation reports. These reports are external
research notes, outside the repository and all build inputs. The contract
below contains the decisions needed for implementation. Production modules live under
packages/belay-foundations/BelayFoundations. Clients live in tests/foundations.

The design retains the finite core and extends it with optional interpreters,
scoped names, compatible finite cuts and explicit observation contracts.

## Execution and proofs

[The v2 contract](../packages/belay-foundations/spec/semantics-v2.md) records
the design decisions. Spec, Interpret, Stateful and MixedReplay implement
one application with direct and relational interpretations. Scope supplies
names. Slice, Resumption and Checkpoint connect finite steps with guarded
recursion and interleaving. Completion and Observation relate cuts to
complete labelled executions and state the hypotheses for substitution.

The downstream clients Mixed, Scoped, Boundaries and Progress cover the
shared worker, independent draws, replay, rollback, checkpoint identity,
the point of commitment and the limits of prefix evidence. The module
map and executable import policy include the ten new optional roots.

Focused Nix checks passed. `just test-foundations` built the external
clients and inspected 3,073 project declarations, 2,408 compiler auxiliaries
and 59 modules. The portable host suite skipped the seven delegation cases.
`just test-relational` checked the downstream imports and signatures and
passed 600 SQLite comparisons, 100 native rankings and seven controls.
No prediction code or judge input changed.

## Independent review

AGY returned no usable report on either attempt. Claude reviewed fecb477a
and identified two required changes and six additional findings. The
revision makes terminal handling exhaustive, records the owner request,
clarifies the sources and client descriptions, and pairs the read log with
the simulation proof. All eight findings have a recorded resolution.

## Final verification

The revised package passed the Foundations and Relational Nix checks.
The Foundations audit inspected 3,075 project declarations and 2,408
compiler auxiliaries across the package and clients. The import audit
checked all 59 package modules. The PR reports cover 375 tests. The
full Nix reports cover 1,688 tests in 27 suites, including the PR suites.
Both report sets have zero failures, errors or skips. Verification also
included the source and host Nix checks in the infrastructure scope.

The locked Nix verdict across 62 corpora recorded 5,887 agreements,
2,039 unsupported cases and zero disagreements. No SQL code changed.
