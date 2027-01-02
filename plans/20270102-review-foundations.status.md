# Foundations review follow-up · 2027-01-02

[Task](20270102-review-foundations.task.md) · Base Foundations v2 at 1cf1ad16.
DONE. The review covers the published dependency and migration
stacks. Keep the two follow-ups independent and retain their original
review records and disposition.

## Claims and verification · suzourqr

The plain-words statements for claims, histories, folds, search,
replay and snapshots now give their premises and conclusions.
Tests distinguish the constructors of the operations they observe.
The library and comparison clients keep the existing contracts.
The Relational acceptance record includes the original six measurements
per run and their environment. The acceptance PR supplied the command
and Nix targets missing at the first library revision. The benchmark
and comparison errors identify the failing workload and the values
to check. The thresholds and expected observations remain unchanged.

The host reports the failing phase, field or resource for protocol and
isolation errors. It keeps the existing limits, verdict checks, restart
policy and diagnostic length bound. The host tests check the additional
context for selected failures.

## Review coverage

The six initial reviews of #658 through #660 and #662 through #664
cover 45 findings. The original reports and individual decisions are
in reviews. The first two findings on #662 concerned an unfinished
acceptance task and missing commands. Both were complete on #663.
This follow-up leaves the separate SQLite dependency pin unchanged.

## Focused Nix checks

The Foundations tests and audit, Relational tests, audit and
differential comparison passed. The comparison covered 600 cases,
100 native rankings and seven controls. The audit checked all 249
authored Relational items. The documentation and publicDocumentation
targets passed. The Nix host suite skips the seven cases that require
delegated memory control.

## Independent review · qszwvszw

Claude reviewed 947b432d against Foundations v2. There were no must
findings. All three suggestions are addressed. The task identifies the
intended diagnostic changes. The host and measurement client now both
supply the wall limit. The differential check verifies report names at
both ends of the sample range and for all seven controls.
The Foundations and Relational Nix suites and audits passed again.
