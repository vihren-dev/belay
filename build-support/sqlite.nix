# Build the replacement engine independently of the reference and the parser.
{ pkgs, leanPackage, domainPackage, sources }:
let
  revision = "1cf1ad162eed4ef49b0aa795ff3049a580f5e115";
  pinned = pkgs.fetchzip {
    url = "https://github.com/vihren-dev/belay/archive/${revision}.tar.gz";
    # Historical reports in the repository contain absolute store references.
    # Keep only the two sibling packages from this revision.
    postFetch = ''
      mv "$out" "$TMPDIR/repository"
      mkdir "$out"
      mv "$TMPDIR/repository/packages/"{belay-foundations,belay-relational} "$out/"
    '';
    hash = "sha256-/irrthMXib5EqYSGXwUX/jCE9xyYPRzFN2pBdu2sAjs=";
  };
  foundationsPackage = leanPackage {
    pname = "belay-foundations";
    directory = "packages/belay-foundations";
    source = "${pinned}/belay-foundations";
    targets = [ "BelayFoundations" ];
  };
  relationalPackage = leanPackage {
    pname = "belay-relational";
    directory = "packages/belay-relational";
    source = "${pinned}/belay-relational";
    requires = { "packages/belay-foundations" = foundationsPackage; };
    targets = [ "BelayRelational" ];
  };
in {
  inherit foundationsPackage relationalPackage;
  sqlitePackage = (leanPackage {
    pname = "belay-sqlite"; directory = "packages/belay-sqlite"; source = sources.sqlite;
    requires = {
      "packages/belay-sqlite-domain" = domainPackage;
      "packages/belay-foundations" = foundationsPackage;
      "packages/belay-relational" = relationalPackage;
    };
    failOnWarnings = true; targets = [ "BelaySqlite" ];
  }).overrideAttrs (_: {
    # Lake must replay the local output even in a downstream workspace without Git.
    postPatch = ''
      substituteInPlace lakefile.toml \
        --replace-fail 'git = "https://github.com/vihren-dev/belay"' 'path = "../belay-relational"' \
        --replace-fail 'rev = "${revision}"' "" \
        --replace-fail 'subDir = "packages/belay-relational"' ""
      HOME="$TMPDIR" lake update
    '';
  });
}
