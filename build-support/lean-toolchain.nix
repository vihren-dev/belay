# Official release asset SHA-256 digests; Nix verifies the downloaded archives.
{ pkgs }:
let
  version = "4.36.0";
  archives = {
    aarch64-darwin = {
      platform = "darwin_aarch64";
      hash = "sha256:49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd";
    };
    x86_64-linux = {
      platform = "linux";
      hash = "sha256:2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb";
    };
  };
  archive = archives.${pkgs.stdenv.hostPlatform.system}
    or (throw "Lean toolchain supports only aarch64-darwin and x86_64-linux");
in
assert builtins.readFile ../lean-toolchain == "leanprover/lean4:v${version}\n";
pkgs.stdenv.mkDerivation {
  pname = "belay-lean";
  inherit version;
  src = pkgs.fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-${archive.platform}.tar.zst";
    inherit (archive) hash;
  };
  nativeBuildInputs = [ pkgs.zstd ] ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.autoPatchelfHook ];
  buildInputs = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.stdenv.cc.cc.lib pkgs.gmp pkgs.zlib ];
  dontConfigure = true;
  dontBuild = true;
  dontStrip = true;
  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -R . "$out/"
    runHook postInstall
  '';
  doInstallCheck = true;
  installCheckPhase = ''
    "$out/bin/lean" --version | grep -F 'Lean (version ${version},'
    "$out/bin/lake" --version
  '';
}
