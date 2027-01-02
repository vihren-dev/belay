# SQLite P3 · Execution and state · 2027-01-01

[Task](20270101-sqlite-execution.task.md). DONE on P2 at 95f37aa7.
The SQLite production specification v1 and its public execution contracts
are in `research_notes/belay-foundations/sqlite-design/Production` in the
shared workspace. See `README.md` and `Contracts.md`.
The reference boundary is Belay.Sqlite.Interaction.Admits.
P2 and Foundations v2 are on separate review stacks.

## Scope and proof boundary

P3 depends on the SQLite domain and the exact Foundations v2 revision
`1cf1ad162eed4ef49b0aa795ff3049a580f5e115` from the separate stack.
The Lake manifest pins the commit. The Nix pin also checks the extracted
package hash. Use the local package after the stacks join.

`BelaySqlite.Execution` takes the P2 checked handle and validates the clock
and unknown counter reads on every call. `State` publishes a complete
effect and `Decision` implements concrete replay. The allowed interpreter
uses the same tree. A fresh hidden operation can choose independently.
Reusing one hidden address can restrict replay, so the theorem proves
inclusion. Sharing requires binding a single answer. A receipt is indexed
by the original Lean inputs. Raw logs are not portable input identities.

The permanent engine has no reference dependency. The optional target
`tests.migration` compares the actual public interaction specification.
It keeps supported alternatives of incomplete steps alongside the gap.
The adaptive theorem applies given step correspondence and closure under
the selected invariant. Its transaction instance needs only empty bindings
and a finite client whose requests all use BEGIN, COMMIT or ROLLBACK.
It includes nested and idle errors and the projected deterministic sample.
The comparison retains a separate conversion between P2 requests and
the host's requests, and between standalone and host replies. The public
surface must use one owner for each before cutover. The bridge then goes
away. The setting rules have publication laws. They are outside the
transaction equivalence result. No SQL read or write family is claimed.

## Reuse measurements

Compare authored declarations in the pinned S0 inventory with the new
package using Lean kernel types and bodies. Select state, publication,
control, clock, error and single-step dispatch. Exclude whole-script and
schema interfaces. Check dependencies separately from exact carryover.

| Measure | Implementation | Proof |
| --- | ---: | ---: |
| S0 declarations retained unchanged in the permanent package | 0 of 30 | 0 of 17 |
| Existing definitions or theorems called directly by new bodies | 14 | 4 |
| New definitions including abbreviations, or theorems | 30 | 31 |

The S0 implementation denominator includes five abbreviations. P3 adds
13 data types separately. The new state representation and publication
rules adapt the reference design. The dependency count includes five
domain definitions, eight from Foundations and P2's checked entry.
Proof terms use `Counters.apply_default`, `run_allowed`,
`Request.check_eq_fresh` and `checkBindings_ok_iff`. The Nix audit of 175
kernel theorems, including generated ones, found only `propext`,
`Classical.choice` and `Quot.sound`. These counts measure direct use,
not the size of the imported libraries or time saved.

The disposable comparison has eight definitions including one
abbreviation, four data types and 13 proofs. A separate source count
finds seven explicit references to existing theorems. They cover
resolution and dispatch for the three controls and the reference
execution sample. These do not count as permanent reuse.

## Checks for change vurkrlpr

The focused Nix reports cover packages, migration, model examples,
documentation, theorem dependencies, unreached model laws and the public
documentation inventory. The installed client checks publication,
clock and counter guards, supported and stopped alternatives, shared
values and invalid replay answers. The control fixture mirrors the
central harness workload `p3/transaction-controls` at evidence revision
`991d43f6`. Its configuration uses an experimental SQLite 3.51.0 source
identifier. The example is behavioral evidence for that configuration.

The migration test checks both acceptance theorems for logical axioms
and compiles the three bridge modules under a limit of 100,000 heartbeats
per declaration. The two proof examples in the installed consumer
and its negative example use the same limit. The older expression and
table-rebuild proofs keep their existing limits. The new command
`just test-proof-regressions` selects their Nix suites with the migration
and proof-cost checks.

## Independent review and handoff

The full diff from P2 to `eba447f6` went to AGY twice. Both attempts
exited with code 3 and gave no usable report. The records are
`20270102T000833Z-eba447f6` and `20270102T000918Z-eba447f6`.
There is no automated review verdict. Change `mnvurznn` records these
attempts and closes the implementation task. The stacked PR carries
the final Nix verification and proof regression results.

## Package input inventory

Change `mrkoyosn` classifies `tests/sqlite/Execution.lean` as a private
input of the installed package suite. The host Nix check derived its
shared inputs from that suite and had therefore expected this new file
in unrelated targets. The corrected comparison still checks the exact
file set of each target. The focused Nix input check, package tests and
migration tests passed. No runtime, proof, test budget or suite changed.
