# Select complete component inputs before converting any checkout path to the store.
{ lib, root ? ../. }:
let
  fs = lib.fileset;
  # Prune generated trees even when a developer creates them inside a component.
  clean = path: fs.unions (lib.mapAttrsToList (name: type:
    # `.belay` and `Generated` are tool-owned parts of proofs projects (ADR 0010).
    if builtins.elem name [ ".git" ".jj" ".lake" "build" "dist" "__pycache__" ".belay" "Generated" ] then fs.unions []
    else if type == "directory" then clean (path + "/${name}")
    else if type == "regular" then path + "/${name}" else fs.unions []) (builtins.readDir path));
  filtered = predicate: path: fs.intersection (clean path) (fs.fileFilter predicate path);
  extensions = names: filtered (file: builtins.any file.hasExt names);
  # A Lean package: its Lean sources and its Lake files, relative to the package.
  package = folder: fs.toSource {
    root = folder;
    fileset = fs.unions ([ (extensions [ "lean" ] folder) ]
      ++ map (name: folder + "/${name}") [ "lakefile.toml" "lake-manifest.json" "lean-toolchain" ]);
  };
in {
  foundations = package (root + /packages/belay-foundations);
  foundationsTests = package (root + /tests/foundations);
  foundationsAudit = fs.toSource {
    inherit root;
    fileset = fs.unions [ (root + /lean-toolchain)
      (extensions [ "lean" "toml" "json" "py" ] (root + /packages/belay-foundations))
      (root + /tests/foundations/lakefile.toml)
      (root + /tests/foundations/lake-manifest.json)
      (extensions [ "lean" ] (root + /tests/foundations/FoundationTests))
      (extensions [ "lean" "py" ] (root + /tests/foundations/audit))
      (extensions [ "lean" "py" ] (root + /tests/foundations/host)) ];
  };
  relational = package (root + /packages/belay-relational);
  # Exclude direct audit fixtures and benchmark drivers from the compiled clients.
  relationalTests = let folder = root + /tests/relational; in fs.toSource {
    root = folder;
    fileset = fs.unions [ (extensions [ "lean" ] (folder + /RelationalTests))
      (folder + /RelationalTests.lean) (folder + /lakefile.toml)
      (folder + /lake-manifest.json) (folder + /lean-toolchain) ];
  };
  relationalTrust = fs.toSource {
    inherit root;
    fileset = fs.unions [ (root + /tests/foundations/audit/Runtime.lean)
      (root + /tests/relational/trust.py) ];
  };
  relationalAudit = fs.toSource {
    inherit root;
    fileset = fs.unions [ (root + /packages/belay-relational/spec/Signatures.md)
      (extensions [ "lean" "py" ] (root + /tests/relational/audit)) ];
  };
  relationalDifferential = let folder = root + /tests/relational/differential; in fs.toSource {
    root = folder;
    fileset = extensions [ "in" "py" "json" ] folder;
  };
  relationalBenchmark = let folder = root + /tests/relational/bench; in fs.toSource {
    root = folder;
    fileset = extensions [ "lean" "py" ] folder;
  };
  core = package (root + /packages/belay-core);
  model = fs.toSource {
    root = root + /packages/belay-sqlite-model;
    fileset = fs.unions [
      (extensions [ "lean" ] (root + /packages/belay-sqlite-model/Belay))
      (root + /packages/belay-sqlite-model/lakefile.toml)
      (root + /packages/belay-sqlite-model/lake-manifest.json)
      (root + /packages/belay-sqlite-model/lean-toolchain)
    ];
  };
  # The surface (ADR 0016, D1): its Lean files with its lakefile.lean.
  surface = let folder = root + /packages/belay; in fs.toSource {
    root = folder;
    fileset = fs.unions [ (extensions [ "lean" ] folder) (folder + "/lake-manifest.json") (folder + "/lean-toolchain") ];
  };
  # The text package below the surface (ADR 0016, D2, amended): its Lean files with its
  # lakefile.lean, and the C shim that its precompiled modules link with the parser library.
  # The parser's C is `parser` below.
  text = let folder = root + /packages/belay-sqlite-text; in fs.toSource {
    root = folder;
    fileset = fs.unions [ (extensions [ "lean" ] folder) (folder + "/lake-manifest.json") (folder + "/lean-toolchain")
      (folder + "/c/parser_shim.c") ];
  };
  # The C of the parser library that Lake compiles into the text package (ADR 0023, D2), with the
  # layout of `parser/` in the repository: the committed generated C of each parser and tokenizer
  # (ADR 0029), the C library headers and the library's own files.
  # The text package, and each package that replays it, finds this folder at `../../parser`.
  parser = let folder = root + /parser; in fs.toSource {
    root = folder;
    fileset = fs.unions ([ (folder + /generated) (folder + /c-headers) ]
      ++ map (name: folder + "/${name}") [ "library.c" "library.h" "runtime.h" "tokenizer.c" "library_prefix.h"
        "library_tokenizer.c" "library_parser.c" "library_grammar.c" ]);
  };
  # The thin top-level package that users require and that Reservoir indexes: its Lake files and its
  # one module, which imports the surface. The packages under packages/ do not include these files.
  rootPackage = fs.toSource {
    inherit root;
    fileset = fs.unions (map (name: root + "/${name}") [ "lakefile.toml" "lake-manifest.json" "lean-toolchain" "BelayRoot.lean" ]);
  };
  nativeLibrary = let folder = root + /packages/belay-sqlite-native; in fs.toSource {
    root = folder;
    fileset = fs.unions [ (extensions [ "lean" ] folder) (folder + "/lake-manifest.json")
      (folder + "/lean-toolchain") (folder + "/image.c") ];
  };
  nativeConsumer = package (root + /tests/native-import);
  verifierConformance = package (root + /packages/verifier-conformance);
  modelExamples = package (root + /tests/model);
  docTools = package (root + /packages/public-doc-tools);
}
