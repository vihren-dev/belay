# Collated truth tests

DONE.

SQLite 3.51.0 treats 0.5 IS TRUE COLLATE NOCASE as a truth test
(istrue-710). IS and IS NOT must recognize unquoted TRUE and FALSE
under supported COLLATE clauses, including nested clauses. A column
named true still takes precedence. Numeric values and unary plus
must retain ordinary comparison semantics.

TruthTestExamples checks the selected values through query resolution
and execution. The distinction depends on both syntax and name
resolution in FunctionCalls and Operands (ADR 0013).
