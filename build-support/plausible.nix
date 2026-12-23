# The surface's untrusted sampler, pinned independently of the model and runner.
{ pkgs, leanToolchain }:
let revision = "054b228ce0ac61d767c6e71ba73a24728f191b72";
in (import ./lean-package.nix {
  inherit pkgs leanToolchain;
  pname = "plausible";
  directory = "packages/plausible";
  source = pkgs.fetchzip {
    url = "https://github.com/leanprover-community/plausible/archive/${revision}.tar.gz";
    sha256 = "08pk3a9k2s6l0gwrgfgiv0rkzycgl5wfybg16vvnnjiwckwcvh30";
  };
  # Build with this repository's compiler; do not run the dependency's test suite.
  targets = [ "Plausible" "Plausible:shared" ];
}).overrideAttrs (_: { passthru = { inherit revision; }; })
