# Inspect the compiled modules that each package owns, including standalone modules.
{ pkgs, leanToolchain, fingerprintTools, modelPackage, extraPackages ? [] }:
let
  packages = [ { package = "belay-sqlite-model"; prefix = "Belay"; derivation = modelPackage; } ] ++ extraPackages;
  libDir = p: "${p.derivation}/.lake/build/lib/lean";
in pkgs.runCommand "belay-declaration-fingerprints" {
  nativeBuildInputs = [ leanToolchain pkgs.python3 ];
  PYTHONPATH = fingerprintTools;
  LEAN_PATH = pkgs.lib.concatMapStringsSep ":" libDir packages;
} ''
  mkdir -p "$out" parts
  ${pkgs.lib.concatMapStrings (p: ''
    (cd ${libDir p} && find . -name '*.olean' -printf '%P\n') |
      sed -e 's/\.olean$//' -e 's|/|.|g' |
      awk -v p=${pkgs.lib.escapeShellArg p.prefix} '$0 == p || index($0, p ".") == 1' |
      LC_ALL=C sort > modules
    lean --run ${fingerprintTools}/tools/export_declaration_fingerprints.lean \
      --package ${pkgs.lib.escapeShellArg p.package} --prefix ${pkgs.lib.escapeShellArg p.prefix} \
      --output parts/${pkgs.lib.escapeShellArg p.package} --package-modules modules
  '') packages}
  python3 - "$out/fingerprints.jsonl" <<'PY'
from operator import itemgetter
from pathlib import Path
import json
import sys

key = itemgetter("userName", "package", "visibility", "origin", "kind")
lines = (line for path in Path("parts").iterdir() for line in path.read_text().splitlines(True))
Path(sys.argv[1]).write_text("".join(sorted(lines, key=lambda line: key(json.loads(line)))))
PY
  python3 -m tools.check_declaration_preservation --digest \
    --fingerprints "$out/fingerprints.jsonl" > "$out/digest.sha256"
''
