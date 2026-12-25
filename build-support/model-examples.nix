# Compile the model and conformance examples against their production packages.
{ leanPackage, sources, corePackage, modelPackage, verifierConformance }:
leanPackage {
  pname = "belay-model-examples";
  directory = "tests/model";
  source = sources.modelExamples;
  targets = [ "ModelExamples" ];
  failOnWarnings = true;
  requires."packages/belay-core" = corePackage;
  requires."packages/belay-sqlite-model" = modelPackage;
  requires."packages/verifier-conformance" = verifierConformance;
}
