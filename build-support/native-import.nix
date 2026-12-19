# The optional SQLite reader and the Lake consumer that checks it. Keep the
# bundled SQLite library out of the model, text and ordinary surface builds.
{ pkgs, root, leanPackage, sources, modelPackage, textPackage, surfacePackage, plausiblePackage }:
let
  url = "https://github.com/leanprover/leansqlite";
  revision = "f9cdb9eacb5c8b8ecc02ee9fd9e568d7d28c1416";
  reader = leanPackage {
    pname = "leansqlite";
    directory = "packages/leansqlite";
    source = pkgs.fetchzip {
      url = "${url}/archive/${revision}.tar.gz";
      sha256 = "1wf9bsdh2010qam4x4zjwbzpr0fvb9jdxvqi188mrifvcm2r6w96";
    };
    targets = [ "SQLite" ];
  };
  # Lake resolves inherited path entries relative to the workspace root.
  # Use the same two immutable inputs for the library and the consumer.
  localManifest = directory: packages:
    let
      manifest = builtins.fromJSON (builtins.readFile (root + "/${directory}/lake-manifest.json"));
      path = entry: dir: {
        inherit (entry) name scope inherited manifestFile configFile;
        type = "path";
        dir = "${packages}/${dir}";
      };
      local = entry:
        if entry.name == "leansqlite" then
          assert entry.url == url && entry.rev == revision;
          path entry "leansqlite"
        else if entry.name == "plausible" then
          assert entry.url == "https://github.com/leanprover-community/plausible" && entry.rev == plausiblePackage.revision;
          path entry "belay/.lake/packages/plausible"
        else entry;
    in pkgs.writeText "native-lake-manifest.json" (builtins.toJSON (manifest // { packages = map local manifest.packages; }));
  requires = {
    "packages/belay-sqlite-model" = modelPackage;
    "packages/belay-sqlite-text" = textPackage;
    "packages/belay" = surfacePackage;
    "packages/leansqlite" = reader;
  };
  directory = "packages/belay-sqlite-native";
  library = (leanPackage {
    inherit directory requires;
    pname = "belay-sqlite-native";
    source = sources.nativeLibrary;
    targets = [ "BelayNative" "belayImage" ];
    failOnWarnings = true;
    extraSources.parser = sources.parser;
  }).overrideAttrs (_: {
    postPatch = ''
      substituteInPlace lakefile.lean --replace-fail \
        'require leansqlite from git "${url}" @ "${revision}"' \
        'require leansqlite from "../leansqlite"'
      cp ${localManifest directory ".."} lake-manifest.json
    '';
  });
  consumerDir = "tests/native-import";
  consumer = (leanPackage {
    pname = "belay-native-import-test";
    directory = consumerDir;
    source = sources.nativeConsumer;
    targets = [ "import-test" ];
    failOnWarnings = true;
    executables = true;
    requires = requires // { "${directory}" = library; };
    extraSources.parser = sources.parser;
  }).overrideAttrs (_: {
    postPatch = ''
      cp ${localManifest consumerDir "../../packages"} lake-manifest.json
    '';
  });
in { inherit reader library consumer; }
