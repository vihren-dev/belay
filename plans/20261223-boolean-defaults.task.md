# SQLite negated boolean defaults

DONE. Extend the parenthesized defaults in PR 588. A column with
DEFAULT (NOT TRUE) or DEFAULT (NOT FALSE) supplies 0 or 1 before affinity.
Keep the source spelling, honor explicit values, and retain the distinction
between a literal and an expression when adding a column. Reconstructed
schema SQL must remain valid. Keep unrelated expressions unsupported.

Use SQLite 3.51.0 as the oracle for insertion and for ADD COLUMN on empty
and populated tables. Check translation, schema replay and frozen corpora.
