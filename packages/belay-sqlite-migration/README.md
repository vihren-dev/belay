# Single-connection comparison

Run `just test-proof-regressions` to check the optional migration target
alongside the existing proof workloads. For just this comparison, run
`nix-build build-support/default.nix -A tests.migration --no-out-link`
in the development shell. This test assembles the installed packages,
builds the files under `SqliteMigration` in order and checks the
acceptance theorems for logical axioms only.

* `Interaction` compares admissions with the public reference step. A gap
  ends with the attempted request. An incomplete step can also return a
  reply. Each return must match one joint successor. The client theorem
  requires agreement on the chosen scope and an invariant that each
  reference response preserves.
* `Controls` uses the reference step equations and the publication rule for
  BEGIN in every mode, COMMIT and ROLLBACK with empty binding lists.
* `Acceptance` instantiates these rules with the standalone engine.
  `transaction_clients` proves both directions for every finite client
  in that scope. `transaction_sample` identifies its only observation
  with the projected deterministic sample.
* [Host](SqliteMigration/Host.lean) runs the same public programs on
  the standalone engine. `Host.traces` equates its projected histories
  with the observations of its statement relation for every client.
  `Host.controls` proves equivalence to the reference for clients in
  the control scope. The [application fixture](../../tests/sqlite/Applications.lean)
  checks both chooser paths, error recovery, clock support and snapshots.
* `CleanupCount` connects the reference scan and NULL comparisons to
  the selected cardinality. `CleanupCountDelete` proves that DELETE keeps
  the complementary rowids and cells in scan order.
* `Cleanup.clients` and `Cleanup.sample` cover every finite, reply-dependent
  client over the three plain controls and the sessions COUNT and DELETE.
  The client fixes one NULL polarity. Start with a fresh pinned connection,
  arbitrary session rows, no clock and no parameters. The proof covers
  invalid controls and continuation from the resulting state.

* `ReadCheck` compares the classifier on the same source, context and
  resolved block, including refusal and the three runtime error classes.
  `ReadPage` relates actual permutations and cuts to ranked window results.
  `ReadEmit.allowed_outputOn` connects the installed query to the reference
  output for successful listed reads under its direct dispatch premises.
  `ReadStep.listed` lifts this result through fresh preparation, bindings,
  dispatch and publication for single blocks without nested queries.
  `ReadDelivery` gives the step and client rules conditional on matching
  a continuing, state-preserving read.

The observation retains the full interaction trace, client result and
final session on a return. Stops keep the prefix and kind. The session
view includes the external clock schedule, index, counters, settings,
visible image and optional snapshot. The additional clock field in the
reference script state does not supply time to this interface.

The SQL and database literals in [Text](../../tests/sqlite/Text.lean)
check preparation inputs. [Comparison](../../tests/sqlite/Comparison.lean)
checks both engines after each command, including both database images.
The test compares the native projection against a digest from the central
belay-harness recordings at evidence revision `d9a9b533`. For the complete
history guarantees without this bridge, see the
[installed client](../../tests/sqlite/Cleanup.lean).

These theorems do not cover setting changes, extra bindings, locking,
other statement families or arbitrary extensions. Keep this package out
of both engines. Its request and reply conversions and proofs are
temporary. Retire them with the reference after the public interface
uses one shared set of constructors.

[Read comparisons](../../tests/sqlite/Reads.lean) check 43 prepared
statements and the complete native overlap projection from the central
belay-harness recordings at evidence revision `479788237718`. Native
SQLite 3.51.0 here has a different source ID from the pinned profile.
The finite checks exercise nested expressions, derived tables, aliases,
joins, aggregate orders, page cuts, compounds, errors and support gaps.
Three predicate-backed results use explicit witness checks. The universal
listed-read theorem leaves those predicates and nested dispatch open.

## Write comparisons

[WriteRun](SqliteMigration/WriteRun.lean) equates the full run of each
local write or schema edit with the reference, including readiness,
errors and counts. [WriteStep](SqliteMigration/WriteStep.lean) lifts
this equality to a prepared call with valid bindings, clock and counters.
[WritePublish](SqliteMigration/WritePublish.lean) compares the visible
and saved databases, settings, counters and failure codes.

For INSERT SELECT, [WriteSource](SqliteMigration/WriteSource.lean)
compares all ordered source attempts, including missing entries.
The consumer theorem compares a single selected production, including
the prefix before an error. The readiness comparison covers every
nonempty complete source listing. The production library proves how partial
coverage preserves witnesses and how RETURNING permutes the resulting
rows. Equality of all RETURNING projections and a joint theorem for
arbitrary mixed clients remain open.

[Write fixtures](../../tests/sqlite/Writes.lean) check 40 scripts and
49 traces against the reference. The central belay-harness collection
at `6e3f5e01affd` holds 45 native captures. This SQLite 3.51.0 build
differs in source ID from the pinned profile. Five scripts reach model
limits before the native run ends.

[WriteInvariants](SqliteMigration/WriteInvariants.lean) transfers the
reference preservation rule to the local write effect. Its instances
retain the original assumptions for admission, constraint checks and
foreign-key parent schemas. They cover successful images and the earlier
writes kept by FAIL. Other errors require separate publication reasoning.
