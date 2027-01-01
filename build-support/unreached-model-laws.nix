# Measure model laws against compiled consumers and the selected diagnostic files.
{ pkgs, root ? ../., theoremDependencies, leanToolchain, dependencyTools
, modelExamplesPackage, corePackage, domainPackage, modelPackage, verifierConformance
, modelExamplesLabel ? "belay-sqlite-model-examples", extraDependencies ? []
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
let
  lakefile = builtins.fromTOML (builtins.readFile (root + /tests/model/lakefile.toml));
  manifest = pkgs.writeText "model-example-modules.json" (builtins.toJSON {
    modules = map (name: {
      inherit name;
      package = modelExamplesLabel;
      source = "${modelExamplesPackage}/${builtins.replaceStrings [ "." ] [ "/" ] name}.lean";
    }) (builtins.head lakefile.lean_lib).globs;
  });
  modelExampleDependencies = pkgs.runCommand "belay-model-example-dependencies" {
    nativeBuildInputs = [ leanToolchain pkgs.python3 ];
    PYTHONPATH = dependencyTools;
    LEAN_PATH = pkgs.lib.concatMapStringsSep ":" (p: "${p}/.lake/build/lib/lean")
      [ modelExamplesPackage corePackage domainPackage modelPackage verifierConformance ];
  } ''
    python3 -m tools.theorem_dependencies --manifest ${manifest} \
      --lean ${leanToolchain}/bin/lean --output "$out"
  '';
  consumerReports = [ "${modelExampleDependencies}/dependencies.json" ] ++ extraDependencies;
in pkgs.runCommand "belay-unreached-model-laws" {
  nativeBuildInputs = [ pkgs.python3 ];
  PYTHONPATH = unreachedLawTools;
} ''
  mkdir -p "$out"
  python3 -m tools.unreached_model_laws --dependencies ${theoremDependencies}/dependencies.json \
    ${pkgs.lib.concatMapStringsSep " " (path: "--extra-dependencies ${pkgs.lib.escapeShellArg path}") consumerReports} \
    --diagnostic-root ${diagnosticSources} --output "$out/unreached-model-laws.json"
''
