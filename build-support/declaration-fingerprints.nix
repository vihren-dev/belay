# Inspect the compiled modules that each package owns, including standalone modules.
{ pkgs, leanToolchain, root, modelPackage, extraPackages ? [], extraLeanPaths ? [] }:
let
  withSurface = builtins.any (p: p.package == "belay") extraPackages;
  fingerprintTools = pkgs.lib.fileset.toSource {
    inherit root;
    fileset = pkgs.lib.fileset.unions ([ (root + /tools/__init__.py)
      (root + /tools/export_declaration_fingerprints.lean) (root + /tools/declaration_fingerprints.py)
      (root + /tools/check_declaration_preservation.py) ]
      ++ pkgs.lib.optional withSurface (root + /tools/theorem_dependency_manifest.py));
  };
  # Matches `allModulesPrefix` in `tools/export_declaration_fingerprints.lean`.
  allModulesPrefix = "*";
  packages = [ { package = "belay-sqlite-model"; prefix = "Belay"; derivation = modelPackage; } ] ++ extraPackages;
  libDir = package: "${package}/.lake/build/lib/lean";
in rec {
  declarationFingerprints = pkgs.runCommand "belay-declaration-fingerprints" {
    nativeBuildInputs = [ leanToolchain pkgs.python3 ];
    PYTHONPATH = fingerprintTools;
    LEAN_PATH = pkgs.lib.concatMapStringsSep ":" libDir ((map (p: p.derivation) packages) ++ extraLeanPaths);
  } ''
  mkdir -p "$out" parts
  ${pkgs.lib.optionalString withSurface ''
    # Lean resolves Belay only in the first matching root. Merge the model, text and DSL artifacts.
    python3 - "$LEAN_PATH" <<'PYTHON'
from pathlib import Path
import sys
from tools.theorem_dependency_manifest import merge_libraries
merge_libraries([Path(p) for p in sys.argv[1].split(":")], Path("library"))
PYTHON
    export LEAN_PATH="$PWD/library"
  ''}
  ${pkgs.lib.concatMapStrings (p: ''
    (cd ${libDir p.derivation} && find . -name '*.olean' -printf '%P\n') |
      sed -e 's/\.olean$//' -e 's|/|.|g' |
      awk -v p=${pkgs.lib.escapeShellArg p.prefix} -v all=${pkgs.lib.escapeShellArg allModulesPrefix} 'p == all || $0 == p || index($0, p ".") == 1' |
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
'';
  declarationPreservation = { manifest, fingerprints ? declarationFingerprints }:
    pkgs.runCommand "belay-declaration-preservation" {
      nativeBuildInputs = [ pkgs.python3 ];
      PYTHONPATH = fingerprintTools;
    } ''
      python3 -m tools.check_declaration_preservation --verify --manifest ${manifest} \
        --fingerprints ${fingerprints}/fingerprints.jsonl
      touch "$out"
    '';
}
