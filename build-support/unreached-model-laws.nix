# Measure model laws against compiled consumers and the selected diagnostic files.
{ pkgs, root ? ../., theoremDependencies, extraDependencies ? []
, unreachedLawTools ? pkgs.lib.fileset.toSource {
    inherit root;
    fileset = pkgs.lib.fileset.unions (map (path: root + path) [
      /tools/__init__.py /tools/unreached_model_laws.py /tools/unreached_law_source.py
    ]);
  }
, diagnosticSources ? let
    files = ext: path: pkgs.lib.fileset.fileFilter (file: file.hasExt ext) (root + path);
    unreachedLawDiagnostics = pkgs.lib.fileset.unions [
      (files "lean" /tests/surface) (files "md" /docs) (root + /README.md) (files "md" /skills)
    ];
  in pkgs.lib.fileset.toSource { inherit root; fileset = unreachedLawDiagnostics; }
}:
pkgs.runCommand "belay-unreached-model-laws" {
  nativeBuildInputs = [ pkgs.python3 ];
  PYTHONPATH = unreachedLawTools;
} ''
  mkdir -p "$out"
  python3 -m tools.unreached_model_laws --dependencies ${theoremDependencies}/dependencies.json \
    ${pkgs.lib.concatMapStringsSep " " (path: "--extra-dependencies ${pkgs.lib.escapeShellArg path}") extraDependencies} \
    --diagnostic-root ${diagnosticSources} --output "$out/unreached-model-laws.json"
''
