#!/usr/bin/env bash
# Compile the realizability proofs against the built model package, one file at a time,
# with the .olean files in a scratch directory (default below; pass another as $1).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="${1:-/tmp/claude-1002/adr34-scratch/realizable-lean/olean}"
mkdir -p "$out/Realizable"
cd "$here/../../../packages/belay-sqlite-model"
for m in Lists Block Nested Counterexample; do
  lake env bash -c "LEAN_PATH=$out:\$LEAN_PATH lean -R $here -o $out/Realizable/$m.olean $here/Realizable/$m.lean"
done
lake env bash -c "LEAN_PATH=$out:\$LEAN_PATH lean $here/Axioms.lean"
