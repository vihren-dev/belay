# The SQLite model supplies proof obligations only in the external test package.
{ pkgs, sources, leanToolchain, inventoryTools, docTools, sqlite
, relationalPackage, relationalTests, foundations, modelPackage }:
let
  lean = "${leanToolchain}/bin/lean";
  python = "${pkgs.python3}/bin/python3";
  clientPath = pkgs.lib.concatMapStringsSep ":" (p: "${p}/.lake/build/lib/lean")
    [ relationalTests relationalPackage foundations ];
  check = name: script: pkgs.runCommand "belay-relational-${name}" {} ''
    set -eo pipefail
    export PYTHONPATH=${sources.relationalTrust}/tests/relational
    export HOME="$TMPDIR"
    export LEAN_PATH=${clientPath}
    mkdir -p "$out"
    ${script}
  '';
in {
  relationalAudit = check "audit" ''
    export LEAN_PATH="$LEAN_PATH:${modelPackage}/.lake/build/lib/lean"
    cp -R ${sources.relationalAudit}/. .
    chmod -R u+w packages tests
    cp -R ${relationalPackage}/. packages/belay-relational/
    cp -R ${relationalTests}/. tests/relational/
    ${python} -B tests/relational/audit/check.py --lean ${lean} \
      --inventory ${inventoryTools}/tools/public_doc_inventory.py --helpers ${docTools} \
      --output "$out/coverage.json" | tee "$out/audit.txt"
  '';
  relationalDifferential = check "differential" ''
    export SQLITE3=${sqlite}/bin/sqlite3
    ${python} -B ${sources.relationalDifferential}/compare.py ${lean} | tee "$out/comparison.txt"
  '';
  # Retain the launcher and its inputs. Each invocation takes its own six samples.
  relationalBenchmark = pkgs.writeShellScriptBin "relational-bench" ''
    export LEAN_PATH=${clientPath}
    exec ${python} -B ${sources.relationalBenchmark}/bench.py ${lean}
  '';
}
