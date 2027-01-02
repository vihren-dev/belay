# P6 · SQLite schema and writes · 2027-01-02

[Task](20270102-sqlite-writes.task.md). Base P5 at e82cdb29.
The design record is research_notes/belay-foundations/sqlite-design/Production
(README, Contracts and scopes) in the shared workspace. The reference
operations live under Model.Mutation and Model.Execution.Dispatch.
The installed path extends BelaySqlite.Execution and BelaySqlite.Read.
Only SqliteMigration can depend on both execution stacks.

In progress. Audit shared operations, source choices and publication.

## Domain extraction · rxnqspop

The domain owns the row, schema and trigger operations, query source
faults and ordered prefixes. The two stacks supply their own visible
orders to the shared bounded producer. The reference keeps its effect
handler, output and statement dispatch. Its model import paths now
re-export the shared declarations. Exposing the moved definitions made
two steps in the UPDATE shape proofs redundant. The conclusions and
hypotheses are unchanged.

The coverage reader, conformance input lists and guard locations now
point to the owners of the original declarations. Two stale input paths
failed the first Nix model runs. The corrected Nix model suite passed
94 cases, including stateful generation. The model examples, 38 theorem
dependency checks and unreached model laws passed. The source inventory
was checked with the focused guards. No new mutation behavior was added.

The Nix kernel audit against the S0 inventory at 76142ef0 found 200
extracted ordinary definitions, two aliases, 17 data declarations and
no named proofs. Of the 200, 197 match normalized source. Kernel terms
match for 104 literally and 95 more with relocated references.
CatalogTable.declaredReplace matches source only. The three producer
helpers that now take callbacks get separate counts.
