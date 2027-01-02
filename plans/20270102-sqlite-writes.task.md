# P6 · SQLite schema and writes · 2027-01-02

DONE. The standalone evaluator must run prepared schema edits and mutations
on the live connection with Foundations, without importing the reference
engine or changing the public predictor. Preserve the supported DDL,
INSERT, UPDATE, DELETE, UPSERT, RETURNING, automatic keys, constraints,
foreign keys and trigger behavior. Query-fed writes must consume one
legal source execution and preserve timing of failure, stored effects
and counters on streaming and collected paths.

Use the production specification and scope register M01–M05, M13 and
X02–X04. Exercise real statements, rejected operations, ambiguous sources
and transaction boundaries on both stacks. Check native evidence through
belay-harness and the central store. Include scoped correspondence proofs,
installed package and migration checks, capability checks and the existing
proof performance regression checks. Report implementation and proof reuse
separately. Keep host and prediction routing for P7.
