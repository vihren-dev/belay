# Automatic keys status

Created 2026-12-19. DONE. See [task](20261219-autoincrement.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md),
SQLite 3.51.0 insert.c and test/autoinc.test. Base sqlite-native-import, stacked on #576.
Relevant modules include Resolution/Select/Sources, Catalog/DatabaseData,
Mutation/Writes/RowEngine, Execution/Dispatch/WriteExecution and Check/ReplaySchema.

The catalog projection resolves the two table-name reads as ordinary
unordered queries. S6RulesNegativeCertificates covers the boundary
between a table-only query and an unfiltered schema read.

The grammar carries automatic-key declarations and expands DEFAULT
VALUES to a single row of omitted cells. The catalog creates the internal
table once. The row engine publishes its mark on statement success.
Execution retains that table across the last drop. Replay reconstructs
deleted keys and checks its construction before using a witness.
AutomaticKeyLaws covers the two allocation bounds, the ordinary path
and preservation of the sequence entry across owner-row replacement.

The focused fixtures are AutomaticKeyRuns, CheckRunSchemas, SchemaCreateExamples,
SchemaSendClaims, S6AutoKindRuleCases and ClaimsConditionalCreation. The
verification includes concept boundaries and the Nix suites listed below.
Before the rebase, the Nix scc 3.7.0 comparison with d9ed9e42 added 712 package lines and
201 test lines. All maintained Lean files fit within 350 code lines.

Public review 20261219T160418Z-b56cbd65 prompted a regression with a
foreign key to sqlite_sequence(name). That table has no unique parent
key. The mismatch leaves rename and drop free to edit the sequence.
Updated the proof sketches and the scope of the model restrictions.

The source suite found stale mutation targets for rollback, rename and
drop, plus a syntax fixture that omitted the new flag. Updated the
target strings without changing the properties under test. The size
record now points to the implementation commit for the measurement.

The locked Nix verdict checks 62 corpora with 5,853 agreements and
2,073 unsupported cases. The separate authored sequence case now
agrees with native SQLite under both profiles. Updated its assertions
to require agreement rather than classifying it as unsupported.

The frozen integer_key_desc case caught an extra false boolean in
ordinary syntax. Both kinds of primary key now omit the default field
and read absent flags as false. The historical records are unchanged.
The syntax mapping fixtures check the explicit true flag on both forms.
The size count includes the shared codec helpers.

Three foreign-key examples now discharge the sequence obligations
of CREATE and DROP. The appended index and view add no implicit entry.
Dropping the index leaves the ordinary result intact. The original
theorem statements and axiom checks are unchanged.
The Nix surface suite passed all 241 tests, including those three proofs.

The Nix test-pr, verdict, test-nix (103 tests) and test-scheduled-checks
(56 tests) targets passed. The source suite passed 614 tests. During a
concurrent build the generated state-machine test timed out compiling
mutations. Its original Nix derivation passed all 93 tests in isolation
without any change to the timeout.
The full Nix test-full target passed, including all 47 SELECT checks.

Rebased on the optional native importer. The reader now matches the
implicit system table, including an orphan after DROP, and preserves
stored positive or zero marks with their physical rowids. The standalone
Nix consumer recovered 44, allocated 45 and rejected a negative mark.
Nix scc 3.7.0 counted 124,565 lines, 963 more than the native reader base.

Review 20261219T222734Z-bdeabb46 clarified the work status and size
comparison. Sequence errors now identify the failing rowid, distinguish
owner and mark problems and explain the expected catalog change. The
locked verdict across 62 corpora has 5,853 agreements, 2,073 unsupported
cases and zero disagreements.

The Nix external consumer also checked physical sequence rowid 2 after
dropping the original owner. The new owner retains mark 44. In particular
this checks the system table before any surviving owner in catalog order.
The Nix source checks (614 tests) and test-pr passed.

Final Nix verification on the rebased stack passed test-full including
all 47 SELECT tests, test-scheduled-checks and all 114 test-nix checks.
The final rebase of the reader base changed only its two plan files.
