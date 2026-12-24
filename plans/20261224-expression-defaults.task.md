# M5 SQLite defaults and clocks

In progress. CREATE TABLE admits closed, supported scalar defaults, including
timestamp functions, arithmetic and nested calls. Keep literal readback,
schema text, explicit values, NULL, ADD COLUMN and foreign key behavior.
Reject invalid dependencies and keep unsupported functions and uncertain
evaluation errors outside the model. Omitted values use the insertion clock.
A missing clock permits UPDATE of an empty table and INSERT SELECT over
a provably empty source only where the complete transition is independent
of the clock. Preserve restrictions for aggregates and independent reads.

Verify the catalog and SQL paths against SQLite 3.51.0, including native
import, errors, old rows, empty and populated writes, and frozen predictions.
Prove default substitution, explicit precedence and clock independence.
Follow ADR 0036 and docs/semantic-subset.md.
