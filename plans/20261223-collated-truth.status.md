# Collated truth tests

DONE.

[Task](20261223-collated-truth.task.md). Base f4980bbd.
FunctionCalls classified a collated keyword as an ordinary expression.
Operands already resolves the operand and checks the collation first.

The keyword check now looks through COLLATE clauses and keeps
the existing test for a resolved literal. The modelExamples Nix
report passed (28 tests) and its build checked TruthTestExamples,
including IS NOT, repeated clauses, numeric and unary-plus controls
and the case of a resolved column.

Independent review of ef1757fc had no findings.
The Nix PR reports passed with modelExamples and surfaceAutomation
(42 surface automation tests). The locked Nix verdict passed.
