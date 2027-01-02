# Only this optional client can see both the public reference and the replacement engine.
{ pkgs, root, suite, leanSources, surfaceRoot, leanPackages }:
suite "migration" {
  inputs = [ (leanSources "belay-sqlite-migration") (root + /tests/surface_support.py)
             (root + /tests/sqlite_migration_support.py) (root + /tests/sqlite/Applications.lean)
             (root + /tests/surface/Programs/Reasoning/ApplicationBranchKinds.lean)
             (root + /tests/sqlite/Comparison.lean) (root + /tests/sqlite/Text.lean)
             (root + /tests/sqlite/Reads.lean) (root + /tests/sqlite/Writes.lean) ];
  runtime = pkgs.runCommand "belay-test-migration" {} ''
    mkdir -p "$out/packages"
    ln -s ${surfaceRoot}/lean "$out/lean"
    ln -s ${surfaceRoot}/packages/* "$out/packages/"
    ln -s ${leanPackages."packages/belay-foundations"} "$out/packages/belay-foundations"
    ln -s ${leanPackages."packages/belay-relational"} "$out/packages/belay-relational"
    ln -s ${leanPackages."packages/belay-sqlite"} "$out/packages/belay-sqlite"
  '';
}
