# Compile the model and conformance examples against their production packages.
{ leanPackage, sources, modelDependencies, modelPackage, verifierConformance }:
leanPackage {
  pname = "belay-model-examples";
  directory = "tests/model";
  source = sources.modelExamples;
  targets = [ "ModelExamples" ];
  failOnWarnings = true;
  requires = modelDependencies // {
    "packages/belay-sqlite-model" = modelPackage;
    "packages/verifier-conformance" = verifierConformance;
  };
}
