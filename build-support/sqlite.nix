# Build the replacement engine independently of the reference and the parser.
{ pkgs, leanPackage, domainPackage, sources }:
let
  revision = "1cf1ad162eed4ef49b0aa795ff3049a580f5e115";
  foundationsSource = pkgs.fetchzip {
    url = "https://github.com/vihren-dev/belay/archive/${revision}.tar.gz";
    # Historical reports in the repository contain absolute store references.
    # Only the Foundations package contributes to this fixed output.
    postFetch = ''
      mv "$out" "$TMPDIR/repository"
      mv "$TMPDIR/repository/packages/belay-foundations" "$out"
    '';
    hash = "sha256-6qAAjbvaJozeDFsqBA9H94hXiBBT+v4PDshQZbn3CyU=";
  };
  foundationsPackage = leanPackage {
    pname = "belay-foundations";
    directory = "packages/belay-foundations";
    source = foundationsSource;
    targets = [ "BelayFoundations" ];
  };
in {
  inherit foundationsPackage;
  sqlitePackage = (leanPackage {
    pname = "belay-sqlite"; directory = "packages/belay-sqlite"; source = sources.sqlite;
    requires = {
      "packages/belay-sqlite-domain" = domainPackage;
      "packages/belay-foundations" = foundationsPackage;
    };
    failOnWarnings = true; targets = [ "BelaySqlite" ];
  }).overrideAttrs (_: {
    # Lake must replay the local output even in a downstream workspace without Git.
    postPatch = ''
      substituteInPlace lakefile.toml \
        --replace-fail 'git = "https://github.com/vihren-dev/belay"' 'path = "../belay-foundations"' \
        --replace-fail 'rev = "${revision}"' "" \
        --replace-fail 'subDir = "packages/belay-foundations"' ""
      HOME="$TMPDIR" lake update
    '';
  });
}
