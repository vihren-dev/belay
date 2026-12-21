# Query code during the ADR 0036 migration

[Query](../Query.lean) contains the evaluation rules and their proofs.
[Query.Exec](../Query/Exec.lean) is the entry point for running a query or
checking a proposed certificate inside the model. The code that searches
for a certificate is separate and available through [Finders](../Finders.lean).

- [Evaluation](../Query/Eval/) covers sources, joins, grouping, windows and
  compound queries.
- [Calm](../Query/Calm/) covers readiness, clock and counter reads, and
  the integrity and foreign key check pragmas.
- [Steps](../Query/Steps/) covers certificates and the meaning of nested
  and compound results.

[Resolution](../Resolution.lean) resolves names and constructs statements.
Two [preparation files](Preparation/README.md) remain here while the
execution and codec modules move. Query examples and their shared
fixtures live under [tests/model/Queries](../../../../../../tests/model/Queries/).
