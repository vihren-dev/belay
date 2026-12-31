# Belay Foundations · production module map

See the [delivery order](implementation.md) and [acceptance checks](acceptance.md).

Use one Lake package `belayFoundations` in `packages/belay-foundations/`
with Lean library and namespace `BelayFoundations`. Keep it a sibling of
`packages/belay`. Pin the repository Lean toolchain (currently 4.36.0).
The package has zero external Lake requirements. A downstream package
can require it by path. Keep application examples and integration tests
in a separate consumer target. Do not import the existing Belay surface,
SQLite model, native bindings, harness or tooling into Foundations.

## Direct import allowlist

Each row names a public import below `BelayFoundations.` and the only
other internal roots it may import directly. A root may split into private
files subject to the same boundary. A dash means no internal dependencies.
Use Init and Std throughout. Lean metaprogramming imports and experimental
VC generation are restricted to Automation. Isolate host resource controls
in Host. The bare `import BelayFoundations` re-exports Core only.

| Root | May import | Responsibility |
| --- | --- | --- |
| Core | — | Interface, World, Program, End, bind, run and defining equations |
| Contract | Core | Environment projection, validity, extension and evidence |
| Spec | Contract | Joint outcome relations, nonempty tests, projection and coverage |
| Interpret | Spec | Operation handlers, fold and local refinement |
| Stateful | Interpret | State simulation with related successor states |
| MixedReplay | Interpret, Replay | Transfer refinement to represented live batch ends |
| Scope | App | Session, event and task identities for explicit reads |
| Slice | Core | Finite budgets and checkpoint splitting |
| Resumption | Slice | Compatible cuts, recursion, executable cursors and scheduling |
| Checkpoint | Stateful, Resumption | Persist interpreter state through every yield |
| Completion | Slice, Interpret | Paths, global assumptions and outcome projection |
| Observation | Completion, Resumption, Math.Summary | Tests, simulation, congruence and progress |
| Choice | Core | Typed scoped references, reservation supply and request embedding |
| App | Core, Choice | Session, state, errors, atomic, receive, force, lower and observe |
| Math.Indexed | — | Functions, families, restriction, joint image and projection |
| Math.Collection | — | Set, bag, map and weighted relation specifications |
| Math.Order | — | Occurrences, permutations, strict partial orders and pins |
| Math.ListModel | Math.Collection, Math.Order | Executable finite reference operations and refinement |
| Math.Fold | Math.Collection | Aggregation, nested conservation and update laws |
| Math.Summary | Math.Indexed | Sufficiency and stability of summaries |
| Deferred | — | Pure known or pending values at an arbitrary index |
| Tracked | Deferred, Core | Static support, recorded reads and agreement proofs |
| Collection | Deferred, Math.Indexed, Math.ListModel | Shared-index membership, values, order and pipeline equations |
| Collection.Request | Collection, Choice, Contract | Typed requests for observations and coherence obligations |
| History | Math.Indexed, Contract | Semantic event extension, compatibility and successor relations |
| Claim | History | Possible, always, robust, variation and residual propositions |
| Laws.App | App, Claim | Observation equations, composition, error and rollback rules |
| Laws.Loop | Laws.App | Traversals, invariants, nested loops and exits |
| Laws.Local | Laws.App | Lenses, separation, framing and local updates |
| Laws.Collection | Collection, Math.Fold, Math.Summary | Pipeline reasoning, aggregate preservation and summary reuse |
| Search | Claim | Finder, frontier, node accounting, resumability and coverage |
| Search.Proof | Search | Witness validation and residual proof discharge |
| Replay | Search, History | Checkpoint, prefix extension, refinement to History |
| Host | Replay, Search | Interruptible driver, resource accounting and safe restart |
| Automation | Laws.Loop, Laws.Local | Scoped tactics, diagnostics and experimental adapter |

The table permits direct internal edges. Each row exposes its transitive
dependencies to that implementation. Consumers should import the public
roots they use directly. Keep each root's private files acyclic.
Only move shared definitions down when they make sense independently of
both callers. A client-specific bridge stays with the client.

## How to use the boundaries

- **Run a handler.** Import App. Supply the question family, domain state,
  errors and request builders. Lower once per step using the session
  successor. A concrete world can run without a contract. Claiming its
  outcome is permitted requires validity evidence.
- **Model an uncertain collection.** Import Collection for pure operations.
  Use Collection.Request to connect it to execution. A pending function
  can be evaluated at a concrete index. To explore it through Program,
  supply a request implementation and prove that its answers agree with
  the pure view under the contract. Arbitrary Lean closures do not expose
  their reads to an explorer.
- **Prove a handler property.** Import the relevant Laws roots. Instantiate
  the claim for the handler and the chosen observation. Add Automation
  explicitly for generated goals. The application supplies the invariant.
  Supply local collection lemmas explicitly when relevant.
- **Investigate an observation.** Import App and Replay. Supply a handler,
  observation predicate, initial history and lawful finder. Import
  Search.Proof to discharge residuals directly. Host may bound the run.
  Incomplete enumeration retains residual work. Report a capability
  block separately from resource exhaustion.
- **Add a new algorithm.** Put it downstream of the claim it answers.
  Replay candidates or check a proof against that claim. An optimization
  needs refinement evidence including future behavior if used in replay.
  Keep optional Mathlib bridges and external solvers in separate packages.

## Enforcement for the production build

Check actual imports against the table, including private files and
re-exports. Reject cycles and imports outside the package and allowed
toolchain modules. Check the transitive closure too. Core must not depend on any Math
root and no Math root may depend on Core. Math roots may depend on one
another as listed above. App must build without History,
Search, Replay or Automation. History and Claim must build without App
or the explorer. No public law may require Automation or Host. No pure
root may transitively import Host. Build minimal consumer files in a clean
Lake environment with individual imports and no umbrella prelude beyond
Lean's default. Check proof dependencies for placeholders and extra axioms.
Apply the [runtime audit](verification.md) to verdict paths as well.
These checks apply to the complete package at release. The first delivery
contains 13 public roots, Core, Contract, Choice, App, History, Claim,
Deferred, Math.Indexed, Math.Collection, Math.Order, Math.ListModel,
Math.Fold and Math.Summary. Check the actual files as each remaining
root lands. The design graph alone cannot establish compliance.
