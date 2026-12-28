# A11 checks an isolated rebuild with the pinned compiler. No checkout oleans.
{ pkgs, leanToolchain, sources }:
pkgs.runCommand "belay-foundations-audit" {
  nativeBuildInputs = [ leanToolchain pkgs.python3 ];
} ''
  export HOME="$TMPDIR"
  cd ${sources.foundationsAudit}
  mkdir "$out"
  timeout 300 python3 -B tests/foundations/audit/audit.py > "$out/audit.txt"
  cat "$out/audit.txt"
  timeout 90 python3 -B -m unittest discover -s tests/foundations/host -v
''
