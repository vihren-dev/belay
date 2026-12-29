# Standalone relational delivery

See [task](20261229-relational.task.md). Base is foundations-03-validation
at 80708c18. The owner accepted standalone delivery and deferred model
migration. The public contract belongs under packages/belay-relational/spec.
See the library at packages/belay-relational and the clients at tests/relational.

## Library and proof clients

Added the seven modules, 17 public import roots, the standalone v1.1
contract and 20 external clients. The Nix check `just test-relational`
built the library and clients with warnings treated as errors. It covers
the short rolling windows and the downstream SQLite equations.
Focused checks include the source identities, Lean warning policy,
Lean file categories and CI scope. The audit, differential runner and
fresh timing measurement belong to the acceptance PR.
