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
* `CleanupCount` connects the reference scan and NULL comparisons to
  the selected cardinality. `CleanupCountDelete` proves that DELETE keeps
  the complementary rowids and cells in scan order.
* `Cleanup.clients` and `Cleanup.sample` cover every finite, reply-dependent
  client over the three plain controls and the sessions COUNT and DELETE.
  The client fixes one NULL polarity. Start with a fresh pinned connection,
  arbitrary session rows, no clock and no parameters. The proof covers
  invalid controls and continuation from the resulting state.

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
