# Check authored public documentation without adding tools to the conformance runtime.
{ pkgs, leanToolchain, inventoryTools, docTools, corePackage, domainPackage, modelPackage, sqlitePackage,
  foundationsPackage, relationalPackage }:
pkgs.stdenv.mkDerivation {
  pname = "belay-public-documentation";
  version = "1";
  # The inventory reads the sources of the built packages below packages/.
  dontUnpack = true;
  nativeBuildInputs = [ leanToolchain pkgs.python3 ];
  dontConfigure = true;
  buildPhase = ''
    mkdir -p packages
    cp -R ${corePackage} packages/belay-core
    cp -R ${domainPackage} packages/belay-sqlite-domain
    cp -R ${sqlitePackage} packages/belay-sqlite
    cp -R ${modelPackage} packages/belay-sqlite-model
    export LEAN_PATH=${pkgs.lib.escapeShellArg (pkgs.lib.concatMapStringsSep ":"
      (package: "${package}/.lake/build/lib/lean") [ modelPackage domainPackage sqlitePackage foundationsPackage relationalPackage ])}
    python3 ${inventoryTools}/tools/public_doc_inventory.py --root "$PWD" \
      --lean ${leanToolchain}/bin/lean --tools ${docTools} --output "$PWD/build/public-doc-inventory.json"
  '';
  installPhase = ''
    mkdir -p "$out"
    cp build/public-doc-inventory.json "$out/"
  '';
}
