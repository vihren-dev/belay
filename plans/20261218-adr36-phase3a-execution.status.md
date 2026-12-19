# ADR 0036 Phase 3a PR 7. Execution status

Created 2026-12-18. DONE.

See the [task](20261218-adr36-phase3a-execution.task.md),
[ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md)
D2.1, D3, D4 through D6, and the
[Mutation baseline](20261218-adr36-phase3a-mutation.status.md).

## Progress

- Traced classifier imports through Programs/Scripts/SqlAdvance,
  Programs/Clock/SqlExecution, Schema/Dispatch/StatementStep and
  Shared/Execution/SqlState. Programs/Scripts/SqlCounted supplies
  transition proofs, while Shared/Execution/SqlCounted computes the
  transition. Executable output equality depends on its correctness
  proof in Shared/Execution/Output.

### Executable owners

Moved the classifier's statement and script computations into
Execution/State and Execution/Dispatch. Execution.Exec exports the
executable modules. Execution also exports their separated laws.
Output equality still uses its correctness theorem. A catalog
projection law for KeyState supports the foreign key proofs.
The compiler import check found no law modules under Execution.Exec
or Classify. The resolved statement output now lives with dispatch
so the verifier can observe views without the script proofs.

Updated the shadow mutation sources and the instrumentation tool.
The latter observes transitions after counters are applied and reads
the statement and error constructors from their defining modules.
The retained transaction failure and shadow mutation tests passed.
A separate instrumented build reproduced the ordinary answers on
the retained fixtures. Source checks found each mutation anchor once.

The focused Model and Codec builds, Lake shake on the Execution
modules, the import and documentation tests and just dev-build passed.
The local model fingerprint comparison retained every inherited record
and found only the KeyState projection theorem. The final Nix check
will include the examples and the remaining law moves.

### Script and statement laws

Moved the step rule registration, statement and connection laws,
output claims, INSERT outcomes and initial database frame proof to
Execution. The two remaining expression clock rules and the time
keyword resolution rule now share their existing owners with the
sibling cases. The mapped foreign key coverage proof lives with the
Mutation action rules.

Characterizing lemmas now cover the resolution invariant, query
source lookup, query errors, fitting inserts, and clock and counter
reads. The focused builds and import checks passed. The first
downstream build exposed a misplaced import in the Mutation facade.
Moving the import above the module documentation restored the Model
and Codec build. The final quiet statement laws and frame proof also
passed their focused Lake build.

The downstream checks also caught missing imports in SelectCalmRule
and ValueDisplay. Both now use the moved owners. All stages of
just dev-build passed after the fixes and the Mutation rebase.

### Output permissions and statement effects

Moved output permissions, result and table observations, script
steps, and the CREATE and DROP preservation proofs. The proof of
INSERT from SELECT now consumes the outcome API. The focused Lake
build and import check passed. The model fingerprint comparison
preserved every inherited declaration and added only theorems.
All five stages of `just dev-build` passed.

### Write preservation and output claims

Moved the output and run claims, key uniqueness and row preservation
proofs, and statement rewrite laws. The foreign-key comparison proof
for ADD COLUMN lives in Mutation because it uses no execution state.
Catalog exposes the selected child positions and the parent index
bounds. The verification of INSERT from SELECT now uses the successful
upsert summary and the existing constraint proof for inserted rows.
The derived-column backfill proof uses separate facts for readiness,
alias preservation, mixed key comparisons and expression faults.

Focused builds passed for these proofs. The first combined build
found consumers relying on transitive imports for statement execution,
row references and write readiness. Added the direct imports and
confirmed the Model and Codec build before adding the backfill proof.

The backfill proof passed the combined build. The next group covers
write admission, foreign-key counters, transaction outcomes and
schema changes. Its focused build and import check passed. The
combined build identified four more indirect dependencies on
the engine laws and column read conditions. Added direct imports.
The combined Model and Codec build passed and the model fingerprint
comparison again preserved every inherited declaration, with only
new theorems.
All five stages of `just dev-build` passed, including the model examples.

### Copy, control and catalog agreement

Moved the copy and row-preservation theorems, transaction and
statement catalog proofs, script continuation and foreign-key
conditions. The private scan-order argument now lives beside
access-order enumeration in Query. Its public head theorem lets
Execution use the initial scan without unfolding enumeration.
Resolution describes the effect of control statements on the current
and saved catalogs.

Both groups passed their focused builds and import checks. Three
consumers needed direct imports for row atoms, write preservation
and the effect of appending a column on constraints. The combined
Model and Codec build passed after those fixes.

The five stages of `just dev-build` passed. The model fingerprint
comparison preserved every inherited declaration and found only new
theorems.

### Resolver certificates and statement preservation

Resolution now states the schema link with a parameter for the
catalog rewrite relation. Mutation specializes that relation to
the existing outline check and retains the original certificate
statements. The transaction cases each have a separate proof for
the current and saved catalogs. The combined Model and Codec
build passed for this group.

Moved statement preservation, foreign key DROP, script positions
and catalog agreement proofs into Execution. The proofs use public
facts about initial state, table lookup, DROP frames and UPSERT
instead of unfolding definitions across concept boundaries.
The focused builds and import checks passed for both groups.

Updated both structural ownership roots for the relocated script
and conformance laws. The import closure check, all five stages of
`just dev-build` and the model fingerprint comparison passed.
The comparison retained all inherited declarations and added
theorems plus the parameterized schema-link predicate. The task
now follows the optional mutation audit policy.

### Execution claims, dispatch and frames

Moved the remaining statement, script and conformance proofs into
Execution. The model examples and table rebuild proofs now import
the Execution entry point. The example import check rejects direct
imports of Mutation and Execution leaves. The kernel test and Nix
source list point to SuccessfulBodyLaws and ConformanceLaws.

The existing type of `PlainDeleteCoverage.inProjection` names a
private definition. Two local `backward.privateInPublic` settings
keep the declaration private and preserve the public statement.
The declaration comparison checks visibility as well as type and
value hashes. Lake shake found no unused imports in the final batch.
It suggested internal Std.Data.DTreeMap imports in UpsertRuleLaws,
CreateObjectRulesLaws and SchemaSuccessPathLaws. Its explanation
listed only compile-time dependencies. A trial with explicit proof
steps moved the suggestions to other files. The model keeps its
existing prelude boundary and imports no DTreeMap modules.

Focused checks for this batch include the Model and Codec build,
Lake shake, the import closure check, the concept DAG, model
example imports, bag and certificate imports, the conformance
kernel test, declaration fingerprints and `just dev-build`.

## Preservation against Mutation

The [D6.2 manifest](https://github.com/vihren-dev/belay/blob/3291cbcee0e95bd4c39f6ba1cdfa282d5e5216bf/plans/adr36-phase3a-execution-preservation.json)
uses Mutation revision `73cebaf1`. Nix preserved all 15,023
inherited declarations. The 204 additions are 203 theorems and
the proposition `Resolved.Statement.SchemaLinkFor`.

Nix checked all 7,735 authored public entries and loaded all 1,802
selected modules for the dependency report. The Execution.Exec
closure contains 467 model modules. The compiled dependency walk
from executable definitions reached all 38 source proofs, including
six private proofs and three proposition-valued instances. No
separate law module entered the classifier closure.

## PR review

The first whole-PR review timed out. The retry returned one required
correction and ten recommendations. The CREATE INDEX description now
covers both reserved-name checks and the absence of an existing catalog
entry. The BEGIN and definition descriptions cover both alternatives.
The control flag and catalog equations enumerate all statement forms,
so adding a constructor requires checking those equations again.
Both Execution entry modules explain their roles.

The coverage errors identify the retained fixture version or the
missing counter for commit_without_transaction. Six focused tests
passed, including a failure for each trace channel and an incompatible
fixture version. The model build passed with warnings as errors.

Compared the revised local model against the reviewed snapshot.
Only the two new equations changed type fingerprints. Neither is
in the Mutation baseline. The exhaustive isControl_eq proof no
longer depends on propext. The other 14,131 model entries match.

Updated the moved source references in six records and ADR 0022.
All six documentation tests passed. All eleven review findings
are marked fixed. The five dev-build stages, clean Nix documentation
and dependency reports, declaration preservation and reachability
checks passed again. The review fixes preserve the SQL semantics
and the guarantees of the two equations.

## Final verification

The first full run exceeded the package fixture timeout while
compiling the neutral consumer. The seven package checks passed
in isolation. The full rerun used three concurrent Nix jobs with
the original timeouts. All 607 source tests and 55 subtests passed.
The 26 Nix suite reports contain 1,618 tests with no failures,
errors or skips. The full test report is
`/nix/store/ah280b3imvj2p7qclx32cxafcrdpqkmg-belay-test-reports`.

The frozen-corpus verdict passed. The report is
`/nix/store/lrwkaz7rs8677vlasfmgwsz92g631a6r-belay-verdict`.
All 103 host tests in `just test-nix` passed.
All 56 scheduled checks passed after the host tests.
The report is
`/nix/store/c2pf5b2qj8fs7qsbzhsifbfp4x0ax7aw-belay-scheduled-check-reports`.
The optional mutation audit did not run.
