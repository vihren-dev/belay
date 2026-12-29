# Invoke with nix-build build-support/default.nix -A TARGET (flakes enabled).
{ root ? ../.
, system ? builtins.currentSystem
, pkgs ? import ./locked-nixpkgs.nix { inherit system; }
, native ? import ../nix/sqlite.nix { inherit pkgs; }
, referenceRevision ? null
}:
let
  sources = import ./sources.nix { inherit (pkgs) lib; inherit root; };
  leanToolchain = import ./lean-toolchain.nix { inherit pkgs; };
  inventoryTools = pkgs.lib.fileset.toSource {
    root = ../.;
    fileset = pkgs.lib.fileset.unions [ ../tools/public_doc_coverage.py ../tools/public_doc_inventory.py ];
  };
  dependencyTools = pkgs.lib.fileset.toSource {
    inherit root;
    fileset = pkgs.lib.fileset.unions [ (root + /tools/__init__.py)
      (pkgs.lib.fileset.fileFilter (file: pkgs.lib.hasPrefix "theorem_dependenc" file.name
        && builtins.any file.hasExt [ "py" "html" "css" "js" "lean" ]) (root + /tools)) ];
  };
  # One Nix derivation for each Lean package under packages/ (ADR 0010 section 7).
  leanPackage = arguments: import ./lean-package.nix ({ inherit pkgs leanToolchain; } // arguments);
in rec {
  inherit leanToolchain sources;
  foundationsAudit = import ./foundations-audit.nix { inherit pkgs leanToolchain sources; };
  foundations = leanPackage {
    pname = "belay-foundations"; directory = "packages/belay-foundations"; source = sources.foundations;
    failOnWarnings = true;
    targets = [ "BelayFoundations" ];
  };
  foundationsTests = leanPackage {
    pname = "belay-foundations-tests"; directory = "tests/foundations"; source = sources.foundationsTests;
    failOnWarnings = true;
    requires."packages/belay-foundations" = foundations;
    targets = [ "FoundationTests" ];
  };
  relationalPackage = leanPackage {
    pname = "belay-relational"; directory = "packages/belay-relational"; source = sources.relational;
    failOnWarnings = true;
    requires."packages/belay-foundations" = foundations;
    targets = [ "BelayRelational" ];
  };
  # Only these downstream clients need both the generic library and the SQLite model.
  relationalTests = leanPackage {
    pname = "belay-relational-tests"; directory = "tests/relational"; source = sources.relationalTests;
    failOnWarnings = true;
    requires = {
      "packages/belay-relational" = relationalPackage;
      "packages/belay-foundations" = foundations;
      "packages/belay-sqlite-model" = modelPackage;
      "packages/belay-core" = corePackage;
    };
    targets = [ "RelationalTests" ];
  };
  inherit (import ./relational.nix {
    inherit pkgs sources leanToolchain inventoryTools docTools relationalPackage relationalTests foundations modelPackage;
    inherit (native) sqlite;
  }) relationalAudit relationalDifferential relationalBenchmark;
  corePackage = leanPackage {
    pname = "belay-core"; directory = "packages/belay-core"; source = sources.core;
    failOnWarnings = true;
    targets = [ "Belay.Core" "Belay.Core:shared" ];
  };
  modelPackage = leanPackage {
    pname = "belay-sqlite-model"; directory = "packages/belay-sqlite-model"; source = sources.model;
    failOnWarnings = true;
    requires."packages/belay-core" = corePackage;
    sharedRequires = [ "packages/belay-core" ];
    # Bare Lean resolves the first Belay directory on LEAN_PATH, even for imported core modules.
    postInstall = ''
      ln -s ${corePackage}/.lake/build/lib/lean/Belay/Core{,.*} "$out/.lake/build/lib/lean/Belay/"
    '';
    targets = [ "Belay.Sqlite.Model" "Belay.Sqlite.Model.Codec"
                "Belay.Sqlite.Model:shared" "Belay.Sqlite.Model.Codec:shared" ];
  };
  modelExamplesPackage = import ./model-examples.nix {
    inherit leanPackage sources corePackage modelPackage verifierConformance;
  };
  sqlite3534 = native.sqlite3534;
  docGen4 = import ./doc-gen4.nix { inherit pkgs leanToolchain; };
  apiReferenceCore = import ./api-reference-core.nix { inherit pkgs leanToolchain docGen4; };
  apiReferenceBase = import ./api-reference.nix { inherit pkgs leanToolchain docGen4 corePackage modelPackage; core = apiReferenceCore; };
  apiReference = import ./api-reference-links.nix { inherit pkgs; base = apiReferenceBase; revision = referenceRevision; };
  publicDocumentation = import ./public-documentation.nix { inherit pkgs leanToolchain inventoryTools docTools corePackage modelPackage; };
  theoremDependencies = import ./theorem-dependencies.nix {
    inherit pkgs leanToolchain dependencyTools corePackage modelPackage textPackage
      surfacePackage verifierConformance plausiblePackage;
  };
  unreachedModelLaws = import ./unreached-model-laws.nix { inherit pkgs root theoremDependencies
    leanToolchain dependencyTools modelExamplesPackage corePackage modelPackage verifierConformance; };
  conformanceNative = import ./conformance-native.nix { inherit pkgs; };
  conformanceDocs = import ./conformance-docs.nix {
    inherit pkgs; inherit (conformanceNative) fixture upstream;
  };
  allTests = import ./tests.nix {
    inherit pkgs leanToolchain native conformance modelPackage modelExamplesPackage root theoremDependencies;
    parserLibrary = parserLibrary.testRoot;
    inherit leanPackages surfacePackage textPackage;
    nativeImportConsumer = nativeImport.consumer;
  };
  # Main pushes and scheduled runs build these suites with `just test-scheduled`.
  scheduledSuites = builtins.fromJSON (builtins.readFile ../tests/nix_scheduled_suites.json);
  tests = pkgs.lib.removeAttrs allTests scheduledSuites;
  scheduledTests = pkgs.lib.getAttrs scheduledSuites allTests;
  # CI builds each mutant suite in a separate job with `just test-mutants SUITE`.
  mutantSuites = builtins.fromJSON (builtins.readFile ../tests/nix_mutant_suites.json);
  # `just test-full` also runs the suites that the local development loop skips.
  developmentTests = pkgs.lib.removeAttrs tests [ "model" "columnDefaults" "schemaChanges" "queries" "coverageStatements" "coverageFeatures" "frozen" "corpora" ];
  # Give each test report a stable suite path such as build/nix-tests-full/frozen/junit.xml.
  testReports = pkgs.linkFarm "belay-test-reports" tests;
  developmentTestReports = pkgs.linkFarm "belay-development-test-reports" developmentTests;
  scheduledTestReports = pkgs.linkFarm "belay-scheduled-test-reports" scheduledTests;
  # The scheduled suites that the `full` scope runs in the check job: all but the mutant suites.
  scheduledCheckReports = pkgs.linkFarm "belay-scheduled-check-reports"
    (pkgs.lib.removeAttrs scheduledTests mutantSuites);
  # The binding of the parser library and the translation of SQL text, below the surface
  # (ADR 0016, D2, amended). Lake compiles the parser's C from `parser/` (ADR 0023).
  textPackage = leanPackage {
    pname = "belay-sqlite-text";
    failOnWarnings = true;
    directory = "packages/belay-sqlite-text";
    source = sources.text;
    # Lake loads these shared libraries for consumers of the translation program.
    targets = [ "BelaySqliteText" "BelaySqliteText:shared" "parserLibrary:shared" "belay-sqlite-translate" ];
    requires."packages/belay-core" = corePackage;
    requires."packages/belay-sqlite-model" = modelPackage;
    sharedRequires = [ "packages/belay-sqlite-model" ];
    executables = true;
    extraSources.parser = sources.parser;
    # Lake compiles the parser's C with the Lean toolchain; the build has no other C compiler.
    withoutSystemCompiler = true;
  };
  # Sampling belongs to the surface; the model and conformance runner do not require it.
  plausiblePackage = import ./plausible.nix { inherit pkgs leanToolchain; };
  # The surface that users import (ADR 0016, D1). It is not part of the conformance runtime;
  # tests.surface checks it and its layer rules.
  surfacePackage = let
    # Read-only evaluation can compute a filtered store path before that path exists.
    manifest = builtins.fromJSON (builtins.readFile (root + /packages/belay/lake-manifest.json));
    sampler = pkgs.lib.findFirst (entry: entry.name == "plausible") null manifest.packages;
    url = "https://github.com/leanprover-community/plausible";
    localManifest = manifest // { packages = map (entry:
      if entry.name != "plausible" then entry else {
        inherit (entry) name scope inherited manifestFile configFile;
        type = "path"; dir = ".lake/packages/plausible";
      }) manifest.packages; };
  in assert sampler.type == "git" && sampler.url == url && sampler.rev == plausiblePackage.revision;
  (leanPackage {
    pname = "belay";
    failOnWarnings = true;
    directory = "packages/belay";
    source = sources.surface;
    # The shared library is what Lake loads for a file that imports `Belay`, after the text package's.
    # The SQL-file checker is the only executable (ADR 0017, S7); it is not part of the conformance runtime.
    targets = [ "Belay" "Belay:shared" "belay-sql-check" ];
    executables = true;
    requires."packages/belay-core" = corePackage;
    requires."packages/belay-sqlite-model" = modelPackage;
    requires."packages/belay-sqlite-text" = textPackage;
    requires."packages/belay/.lake/packages/plausible" = plausiblePackage;
    sharedRequires = [ "packages/belay-sqlite-model" "packages/belay-sqlite-text"
      "packages/belay/.lake/packages/plausible" ];
    extraSources.parser = sources.parser;
  }).overrideAttrs (_: {
    # Nix supplies this exact source; Lake must use the local output without cloning it.
    postPatch = ''
      substituteInPlace lakefile.lean --replace-fail \
        'require plausible from git "${url}" @ "${plausiblePackage.revision}"' \
        'require plausible from ".lake/packages/plausible"'
      cp ${pkgs.writeText "surface-lake-manifest.json" (builtins.toJSON localManifest)} lake-manifest.json
    '';
  });
  nativeImport = import ./native-import.nix {
    inherit pkgs root leanPackage sources corePackage modelPackage textPackage surfacePackage plausiblePackage;
  };
  # The in-process SQLite parser library of the harness and the surface; tests.parserLibrary checks it.
  parserLibrary = import ./parser-library.nix { inherit pkgs leanToolchain root; };
  verifierConformance = leanPackage {
    pname = "belay-conformance-package";
    directory = "packages/verifier-conformance";
    source = sources.verifierConformance;
    targets = [ "VerifierConformance" "conformance-runner" ];
    requires."packages/belay-core" = corePackage;
    requires."packages/belay-sqlite-model" = modelPackage;
    executables = true;
  };
  # The replay suite reconstructs the package layout.
  leanPackages = {
    "packages/belay-core" = corePackage;
    "packages/belay-sqlite-model" = modelPackage; "packages/verifier-conformance" = verifierConformance;
    "packages/public-doc-tools" = docTools;
  };
  # The documentation inventory's Lean part; publicDocumentation and tests.documentation use it.
  docTools = leanPackage {
    pname = "belay-doc-tools"; directory = "packages/public-doc-tools"; source = sources.docTools;
    targets = [ "PublicDocSyntax" "PublicDocInventory" ];
  };
  # The conformance runner and its library modules, and the translation program, which the harness
  # and the judge's subject run. The program finds the parser library by its path in the Nix store.
  conformanceRuntime = pkgs.runCommand "belay-conformance-runtime" { } ''
    mkdir -p "$out/.lake/build/bin" "$out/.lake/build/lib"
    cp -R ${verifierConformance}/.lake/build/lib/lean "$out/.lake/build/lib/"
    cp ${verifierConformance}/.lake/build/bin/conformance-runner "$out/.lake/build/bin/"
    cp ${textPackage}/.lake/build/bin/belay-sqlite-translate "$out/.lake/build/bin/"
  '';
  conformance = pkgs.runCommand "belay-conformance" {} ''
    mkdir -p "$out"
    ln -s ${leanToolchain} "$out/lean"
    ln -s ${conformanceRuntime}/.lake "$out/.lake"
    mkdir -p "$out/packages"
    ln -s ${corePackage} "$out/packages/belay-core"
    ln -s ${modelPackage} "$out/packages/belay-sqlite-model"
  '';
  # The runner built against an instrumented copy of the model's sources, which compiles here.
  conformanceCoverage = (leanPackage {
    pname = "belay-conformance-coverage";
    directory = "packages/verifier-conformance";
    source = sources.verifierConformance;
    targets = [ "conformance-runner" ];
    requires."packages/belay-core" = corePackage;
    requires."packages/belay-sqlite-model" = sources.model;
    executables = true;
  }).overrideAttrs (old: {
    postPatch = ''
      ${pkgs.python3}/bin/python3 ${../conformance/instrument_model.py} ../..
    '';
    installPhase = ''
      mkdir -p "$out/.lake/build/bin"
      cp .lake/build/bin/conformance-runner "$out/.lake/build/bin/"
      cp ../../coverage-sites.json "$out/"
    '';
  });
}
