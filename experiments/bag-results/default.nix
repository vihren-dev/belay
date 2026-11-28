# Experiments for query results as bags: native SQLite probes and the kernel cost of three
# decisions of bag equality, against the pinned toolchain, model package and SQLite.
{ system ? builtins.currentSystem }:
let
  pkgs = import ../../build-support/locked-nixpkgs.nix { inherit system; };
  build = import ../../build-support/default.nix { inherit system pkgs; };
  native = import ../../nix/sqlite.nix { inherit pkgs; };
  source = pkgs.lib.fileset.toSource {
    root = ./.;
    fileset = pkgs.lib.fileset.fileFilter
      (file: file.hasExt "py" || file.hasExt "sql" || file.hasExt "sh" || file.hasExt "expected") ./.;
  };
in pkgs.runCommand "bag-results-experiments" {
  nativeBuildInputs = [ build.leanToolchain pkgs.python3 pkgs.coreutils pkgs.diffutils ];
} ''
  cp -r ${source} work
  chmod -R u+w work
  cd work
  export LEAN_PATH="${build.modelPackage}/.lake/build/lib/lean"
  mkdir -p "$out"
  # The probe script gives sqlite3 itself 60 seconds.
  timeout 120 bash probes/run-probes.sh ${native.sqlite}/bin/sqlite3
  python3 kernel_cost.py "$out"
  printf '%s\n' '${build.modelPackage}' > "$out/model-path.txt"
  printf '%s\n' '${build.leanToolchain}' > "$out/toolchain-path.txt"
  printf '%s\n' '${native.sqlite}' > "$out/sqlite-path.txt"
''
