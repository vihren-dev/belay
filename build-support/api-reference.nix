# Add our public modules to a copy of the cached core documentation and write the pages.
# Source links contain a placeholder, so this build depends only on the Lean sources, the core
# build and the pinned tools; api-reference-links.nix adds the checked commit in a cheap step.
{ pkgs, leanToolchain, docGen4, core, corePackage, domainPackage, modelPackage }:
let
  sourceRules = pkgs.writeTextDir "tools/source_revision.py"
    (builtins.readFile ../tools/source_revision.py);
in
pkgs.stdenv.mkDerivation {
  pname = "belay-api-reference-base";
  version = "2";
  # The model comes built from its package derivation; doc-gen4 only reads it.
  dontUnpack = true;
  nativeBuildInputs = [ leanToolchain pkgs.python3 ];
  dontConfigure = true;
  buildPhase = ''
    export HOME="$TMPDIR"
    mkdir -p build packages
    cp -R ${corePackage} packages/belay-core
    cp -R ${domainPackage} packages/belay-sqlite-domain
    cp -R ${modelPackage} packages/belay-sqlite-model
    chmod -R u+w packages
    # Lake puts Core first. Lean resolves the whole Belay namespace there.
    ln -s ${modelPackage}/.lake/build/lib/lean/Belay/Sqlite \
      packages/belay-core/.lake/build/lib/lean/Belay/Sqlite
    cp -R ${core} build/reference
    chmod -R u+w build/reference
    PYTHONPATH=${sourceRules} python3 ${../tools/api_reference.py} --root "$PWD" \
      --executable ${docGen4}/bin/doc-gen4 --build "$PWD/build/reference"
  '';
  installPhase = ''
    mkdir -p "$out"
    cp -R build/reference/doc/. "$out/"
    cp ${./doc-gen4-sources.json} "$out/doc-gen4-sources.json"
  '';
}
