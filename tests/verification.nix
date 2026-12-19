# Keep tier selection outside build-support. Surface tests include its Nix sources.
{ system ? builtins.currentSystem, prExtra ? "[]" }:
let
  pkgs = import ../build-support/locked-nixpkgs.nix { inherit system; };
  inherit (import ../build-support/default.nix { inherit system pkgs; }) tests;
  baseline = builtins.fromJSON (builtins.readFile ./nix_pr_suites.json);
  releaseOnly = builtins.fromJSON (builtins.readFile ./nix_release_suites.json);
  selected = pkgs.lib.unique (baseline ++ builtins.fromJSON prExtra);
in {
  prTestReports = pkgs.linkFarm "belay-pr-reports" (pkgs.lib.getAttrs selected tests);
  nightlyTestReports = pkgs.linkFarm "belay-nightly-reports"
    (builtins.removeAttrs tests releaseOnly);
}
