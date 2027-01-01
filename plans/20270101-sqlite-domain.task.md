# P1 · Extract the SQLite domain · 2027-01-01

The shared domain must build independently of the SQLite evaluator, the parser,
Belay Core and external packages. Keep the existing public declarations of
Values, Forms, Catalog, Expressions and Resolution available through the
model. Preserve executable and proof import boundaries, diagnostic traces,
instances and acceptance conditions. The reference keeps its bag comparison
adapter. The catalog and the reference must use one copy of their pure helpers.

Acceptance covers a clean standalone domain build, consumer and proof builds,
the concept graph, source ownership, executable imports, law audit and
resolution probes. Compare declaration types and bodies against the pinned
original where extraction permits. Account for relocated private names,
attributes and helper dependencies. Require the locked conformance verdict
and the existing application claims. No new SQL behavior or prediction path.

The original 159 modules have three dependencies into Bags. The shared
declaration namespaces differ from the new physical module root. Check
downstream Lake imports, Nix source selection, proof tooling and native
linking as well as Lean imports. See ADR 36 and the P1 status record.

**DONE** for P1. The [status record](20270101-sqlite-domain.status.md)
identifies the retained adapter, checker change and verification evidence.
