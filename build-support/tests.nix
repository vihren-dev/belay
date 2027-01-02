# Independent pytest targets: Nix owns isolation, dependency identity and reuse.
{ pkgs, leanToolchain, theoremDependencies, modelPackage, modelExamplesPackage, parserLibrary, conformance, root ? ../.
# Lean package outputs by their folder in the repository layout (default.nix); the `packages` suite replays them.
, leanPackages
# The surface package and the text package below it; the `surface` suite checks them.
, surfacePackage, textPackage, nativeImportConsumer
, native ? import ../nix/sqlite.nix { inherit pkgs; }
, conformanceNative ? import ./conformance-native.nix { inherit pkgs; }
}:
let
  fs = pkgs.lib.fileset;
  leanSources = package: let path = root + "/packages/${package}"; in
    fs.difference (fs.fileFilter (file: file.hasExt "lean") path) (fs.maybeMissing (path + "/.lake"));
  sources = import ./sources.nix { inherit (pkgs) lib; inherit root; };
  # The text package reads `../../parser` when Lake replays it in the surface root (ADR 0023, D2).
  parserSources = sources.parser;
  common = map (name: root + "/${name}") [
    "pytest.ini" "conftest.py" "tests/__init__.py" "tests/runtime_support.py" "tests/runtime_fixtures.py"
    "tools/__init__.py" "tools/observability_pytest.py" "tools/observability_provenance.py" "tools/observability_records.py"
    "tools/observability_spool.py" "tools/observability_upload.py" "tools/observability_logs.py"
  ];
  python = name: pkgs.python3.withPackages (ps: [ ps.pytest ps.pytest-timeout
    (pkgs.callPackage (root + /nix/pytest-reportlog.nix) {}) ]
    ++ pkgs.lib.optional (name == "model") ps.hypothesis);
  # Each test has its own limit, so a hang fails with the name of the test. Nix runs suites
  # in parallel, so the suite limit only guards against a hang outside a test and must not
  # depend on how many suites share the CPU (reports/20261006-hosted-model-timeout/README.md).
  testTimeoutSeconds = 300;
  # Hosted macOS runs the suites about 2.1 times slower than Linux: the `surface` suite took 444 s
  # locally and 932 s there, and `surfaceS6` stopped at 1200 s after 69 of 84 tests (#396). The
  # suites still run in parallel there, so the check stays inside the job's limit of 120 minutes.
  suiteTimeoutSeconds = if pkgs.stdenv.hostPlatform.isDarwin then 2400 else 1200;
  # A mutant suite (tests/nix_mutant_suites.json) runs alone on its own CI runner, and its tests
  # take about 4 minutes each there, so it gets a larger limit; each test keeps its own limit.
  mutantSuiteTimeoutSeconds = 2700;
  # Print the first reported mutation failure before later groups exhaust the suite budget.
  mutantSuites = builtins.fromJSON (builtins.readFile (root + /tests/nix_mutant_suites.json));
  # The SQL frontend modules that the conformance suites import.
  # tests/test_conformance_frontend.py checks this list against the actual imports.
  frontend = map (name: root + "/${builtins.replaceStrings [ "." ] [ "/" ] name}.py")
    (builtins.fromJSON (builtins.readFile (root + /tests/conformance_frontend.json)));
  # The package outputs in the repository layout. Each package folder is a real folder, so the relative
  # paths of its requirements resolve here; its entries link to the store, because Lake must not write.
  packageRoot = pkgs.runCommand "belay-test-packages" {} ''
    mkdir -p "$out"
    ln -s ${leanToolchain} "$out/lean"
    ${pkgs.lib.concatStrings (pkgs.lib.mapAttrsToList (path: package: ''
      mkdir -p "$out/${path}"
      for entry in $(ls -A ${package}); do ln -s "${package}/$entry" "$out/${path}/$entry"; done
    '') leanPackages)}
  '';
  # The compiler and the built documentation tool, for the inventory's fixture tests.
  documentationRoot = pkgs.runCommand "belay-test-documentation" {} ''
    mkdir -p "$out/packages"
    ln -s ${leanToolchain} "$out/lean"
    ln -s ${leanPackages."packages/public-doc-tools"} "$out/packages/public-doc-tools"
  '';
  # The surface (ADR 0016, D1) in the repository layout, with the text package and the model.
  surfaceRoot = pkgs.runCommand "belay-test-surface" {} ''
    mkdir -p "$out/packages"
    ln -s ${leanToolchain} "$out/lean"
    ln -s ${surfacePackage} "$out/packages/belay"
    ln -s ${textPackage} "$out/packages/belay-sqlite-text"
    ln -s ${leanPackages."packages/belay-core"} "$out/packages/belay-core"
    ln -s ${leanPackages."packages/belay-sqlite-domain"} "$out/packages/belay-sqlite-domain"
    ln -s ${modelPackage} "$out/packages/belay-sqlite-model"
    ln -s ${parserSources} "$out/parser"
    # The files of the top-level package, at their paths in the repository: the tests of a
    # requirement on the repository root copy them into their layout.
    for entry in $(ls -A ${sources.rootPackage}); do ln -s "${sources.rootPackage}/$entry" "$out/$entry"; done
  '';
  # The layer test checks the permanent packages. Only tests.migration consumes the comparison sources.
  packageSources = map (package: fs.difference (fs.fileFilter (file: file.hasExt "lean" || file.hasExt "toml")
    (root + "/packages/${package}")) (fs.maybeMissing (root + "/packages/${package}/.lake")))
    (builtins.attrNames (pkgs.lib.filterAttrs (name: type: type == "directory" && name != "belay-sqlite-migration")
      (builtins.readDir (root + /packages))));
  suite = name: { inputs, runtime, tools ? [], environment ? {}, timeout ? suiteTimeoutSeconds }:
    let
      files = (builtins.fromJSON (builtins.readFile (root + /tests/nix_suites.json))).${name};
      file = builtins.head files;
      extraFiles = builtins.tail files;
    in pkgs.stdenvNoCC.mkDerivation ({
      pname = "belay-test-${name}";
      version = "1";
      src = fs.toSource { inherit root; fileset = fs.unions (common ++ [ (root + "/${file}") ] ++ (map (name: root + "/${name}") extraFiles) ++ inputs); };
      nativeBuildInputs = [ (python name) ] ++ tools;
      dontConfigure = true;
      dontBuild = true;
      installPhase = ''
        export HOME="$TMPDIR"
        export PYTEST_DISABLE_PLUGIN_AUTOLOAD=1
        export BELAY_OBSERVABILITY_BUILD=1
        export BELAY_OBSERVABILITY_SPOOL="$out/observability"
        set +e
        timeout ${toString timeout} python3 -m pytest ${file} ${pkgs.lib.concatStringsSep " " extraFiles} --runtime-root ${runtime} \
          -p no:cacheprovider -p pytest_timeout --timeout=${toString testTimeoutSeconds}${pkgs.lib.optionalString (builtins.elem name mutantSuites) " --exitfirst"} \
          --junitxml "$out/junit.xml" -v --durations=10
        status=$?
        set -e
        # Failed outputs cannot enter the store; export stopped producers through the build log.
        if [ "$status" -ne 0 ]; then python3 -m tools.observability_logs || true; fi
        exit "$status"
      '';
    } // environment);
  conformanceInputs = import ./conformance-test-inputs.nix { inherit root fs frontend; };
  inherit (conformanceInputs) claims authoredCorpora corpusModules;
  # Keep the Linux suites below 840 s of their 1200 s limit. The earlier surface and checker
  # suites reached 1158 s and 1170 s. Separate the assertion fixtures and schema checker tests.
  # The S6 suite reached 914 s at p90. Its automatic checks and schema tests run separately.
  surfaceFixtures = import ./surface-fixtures.nix { inherit (pkgs) lib; inherit root; };
  surfaceSuite = name: suite name {
    # The example project: the surface tests elaborate its files and build it with Lake.
    inputs = surfaceFixtures name ++ [ (root + /tests/surface_support.py)
               (fs.difference (root + /examples/table-rebuild) (fs.maybeMissing (root + /examples/table-rebuild/.lake)))
               (root + /tests/two_state_support.py)
               (root + /tests/lean_server_support.py) (root + /tests/surface_editor_support.py)
               (root + /tests/proof_cost_support.py)
               (root + /tests/sql_file_support.py)
               (root + /tests/parser_object_symbols.py)
               (root + /tests/s6_check_support.py)
               (root + /tests/surface_automatic_editor_test.py)
               (root + /tests/shared_table_shape_test.py)
               (root + /tests/surface_replay_test.py) (root + /tests/surface_execution_test.py)
               (root + /tests/surface_assertion_examples_test.py)
               (fs.fileFilter (file: file.hasExt "nix") (root + /build-support)) ] ++ packageSources
             ++ frontend ++ [ claims ] ++ authoredCorpora ++ corpusModules;
    runtime = surfaceRoot;
    # The real Lean server reads the UTC zone file when its watchdog starts.
    environment.TZDIR = "${pkgs.tzdata}/share/zoneinfo";
    # The link test reads the dynamic dependencies and the symbols of the Lake outputs.
    tools = [ native.sqlite ] ++ (if pkgs.stdenv.hostPlatform.isLinux then [ pkgs.glibc.bin pkgs.binutils ] else [ pkgs.cctools ]);
  };
in {
  nativeImport = suite "nativeImport" {
    inputs = [ (root + /tests/native-import/fixtures.py) ];
    runtime = nativeImportConsumer;
  };
  # Owner-approved provisional deployment pin; devops#47 will supply the matching deployment revision.
  observability = assert pkgs.clickhouse.version == "26.8.7.19-lts"; suite "observability" {
    inputs = [ (root + /build-support/observability-schema.sql) (root + /tests/observability_support.py) ];
    runtime = pkgs.emptyDirectory;
    environment.BELAY_TEST_CLICKHOUSE = "${pkgs.clickhouse}/bin/clickhouse";
    environment.BELAY_TEST_CLICKHOUSE_VERSION = pkgs.clickhouse.version;
    # The test server listens on 127.0.0.1; the macOS sandbox forbids that without this attribute (#333).
    environment.__darwinAllowLocalNetworking = true;
    # The server reads its zone files from TZDIR; the macOS sandbox forbids the system folder (#347).
    environment.TZDIR = "${pkgs.tzdata}/share/zoneinfo";
    timeout = 120;
  };
  # The parser library: all grammars in one process and, on Linux, the sanitizer job.
  # Its runtime root holds the built inputs, so a harness or model change reuses the result.
  parserLibrary = suite "parserLibrary" {
    inputs = map (name: root + "/tests/${name}.py") [ "parser_inputs" "parser_library_inputs" "parser_library_support" ]
      ++ [ (root + /parser/generated) ];
    runtime = parserLibrary;
  };
  surface = surfaceSuite "surface";
  surfaceAssertions = surfaceSuite "surfaceAssertions";
  surfaceClaims = surfaceSuite "surfaceClaims";
  surfaceChecks = surfaceSuite "surfaceChecks";
  surfaceSchemaChecks = surfaceSuite "surfaceSchemaChecks";
  surfaceS6 = surfaceSuite "surfaceS6";
  surfaceAutomation = surfaceSuite "surfaceAutomation";
  surfaceSelect = surfaceSuite "surfaceSelect";
  surfaceProofCost = surfaceSuite "surfaceProofCost";
  packages = suite "packages" {
    inputs = [ (root + /tests/sqlite/Execution.lean) (root + /tests/sqlite/Cleanup.lean)
               (root + /tests/sqlite/Traversal.lean) (root + /tests/sqlite/Read.lean)
               (root + /tests/sqlite/Write.lean) ]
      ++ map leanSources [ "belay-core" "belay-sqlite-domain" "belay-sqlite-model" ];
    runtime = packageRoot;
  };
  migration = import ./migration-tests.nix { inherit pkgs root suite leanSources surfaceRoot leanPackages; };
  documentation = suite "documentation" {
    inputs = [ (root + /tools/__init__.py) (root + /tools/public_doc_inventory.py) (root + /tools/public_doc_coverage.py)
               (fs.fileFilter (file: file.hasExt "lean" || file.hasExt "py") (root + /tests/public_doc_inventory)) ];
    runtime = documentationRoot;
  };
  theoremDependencies = suite "theoremDependencies" {
    inputs = [ (root + /tools/__init__.py)
      (fs.fileFilter (file: pkgs.lib.hasPrefix "theorem_dependenc" file.name
        && builtins.any file.hasExt [ "py" "html" "css" "js" "lean" ]) (root + /tools))
      (fs.fileFilter (file: file.hasExt "lean" || file.hasExt "py") (root + /tests/theorem_dependencies))
      (root + /tests/theorem_dependency_graph_test.js) ];
    runtime = pkgs.linkFarm "belay-test-theorem-dependencies" [
      { name = "lean"; path = leanToolchain; }
      { name = "theorem-dependencies"; path = theoremDependencies; }
    ];
    tools = [ pkgs.nodejs ];
  };
  modelExamples = suite "modelExamples" {
    inputs = [ (fs.fileFilter (file: file.hasExt "lean" || file.hasExt "toml") (root + /tests/model))
      (root + /tests/test_concept_dag.py) (root + /tests/model_run_imports_test.py)
      (root + /tests/model_finder_imports_test.py) ]
      ++ map leanSources [ "belay-core" "belay-sqlite-domain" "belay-sqlite-model" "verifier-conformance" ];
    runtime = modelExamplesPackage;
  };
} // import ./conformance-test-suites.nix {
  inherit pkgs root fs suite frontend conformance native conformanceNative mutantSuites mutantSuiteTimeoutSeconds;
  inputs = conformanceInputs;
}
