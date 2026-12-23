# Verified substitutions status

Created 2026-12-23. Active. [Task](20261223-compiler-rewrites.task.md)

- Base is the Lean 4.36 upgrade, 9a5b16f3. See
  [ADR 0036 D4 and D6](../docs/adr/adr-0036-concept-modules-and-encapsulation.md),
  tools/theorem_dependency_exporter.lean and tools/theorem_dependency_classifier.py.
  The affected model concepts are Values, Bags, Catalog and Query.
- Proposed D4.2 and D6.3 and added the compiled registration check. The Nix
  tests.theoremDependencies report passed 37 tests, including acceptance of a
  substitution with a private dependency and rejection of local and consumer
  registrations. The supporting exporter adds six Lean code lines.
- Addressed review of the amendment. Kept the prior D4 rule visible, described
  the registration filter, named the classifier attribute and covered scoped
  registration. The revised Nix tests.theoremDependencies report passed 38 tests.
- Amendment ready for owner review. The Nix PR reports and frozen Verdict
  passed on 734bdca0. The model substitutions follow in the dependent PR.
