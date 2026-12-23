# Stable count assignments

DONE.

[Task](20261223-count-updates.task.md). See ADR 0018 and ADR 0036.
StableSelfReads checks the resolved query of a write. QueryOutputs
evaluates a scalar over a single aggregate group.

StableSelfReads admits one aggregate group, with optional filtering
by unchanged source cells and the fixed outer row. StableReadLaws
proves equality of the count result given equal group sizes and proves
that changing a marked source position preserves the result. The
evaluation context must give row-independent subquery answers and
the two scans agree after erasing that one cell in each row.

The Nix queries suite passed 125 tests. Native coverage includes
arithmetic on the count, multiple assignments, an incorrect value,
empty and populated correlated reads and refusal of a changed inner
cell. The test derived from e_update uses a declared key. The four
upstream cases in the task exercise the ingredients separately.

Review clarified the arithmetic law and the reason for the grouping
restriction. A new count(*)+a test exercises the earlier bare-column
restriction. The eval_count proof rules out accepting a column in
the arithmetic expression even when the earlier restriction applies.

The final nine Nix PR reports passed, including 126 query tests,
modelExamples and theoremDependencies. The locked verdict passed.
