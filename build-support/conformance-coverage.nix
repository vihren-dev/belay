# Build the runner against an instrumented copy of the model sources.
{ pkgs, leanPackage, sources, modelDependencies }:
(leanPackage {
  pname = "belay-conformance-coverage";
  directory = "packages/verifier-conformance";
  source = sources.verifierConformance;
  targets = [ "conformance-runner" ];
  requires = modelDependencies // { "packages/belay-sqlite-model" = sources.model; };
  executables = true;
}).overrideAttrs (_: {
  postPatch = ''
    ${pkgs.python3}/bin/python3 ${../conformance/instrument_model.py} ../..
  '';
  installPhase = ''
    mkdir -p "$out/.lake/build/bin"
    cp .lake/build/bin/conformance-runner "$out/.lake/build/bin/"
    cp ../../coverage-sites.json "$out/"
  '';
})
