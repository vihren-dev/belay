"""Source membership expectations for the Nix filesets in build-support/sources.nix."""

PACKAGES: dict[str, str] = {"belay-foundations": "foundations", "belay-relational": "relational",
                            "belay-core": "core", "verifier-conformance": "verifierConformance", "public-doc-tools": "docTools"}
"""The Lean package folders under packages/ that `sources.nix` selects one by one, to their attributes."""
COMPONENTS: set[str] = {"relationalTrust", "relationalAudit", "relationalBenchmark", "relationalDifferential",
                        "foundationsTests", "foundationsAudit", "relationalTests",
                        "model", "surface", "text", "parser", "rootPackage", "modelExamples", "nativeLibrary", "nativeConsumer", *PACKAGES.values()}
DYNAMIC: dict[str, set[str]] = {
    "packages/belay-foundations/BelayFoundations/Core.lean": {"foundations", "foundationsAudit"},
    "tests/foundations/FoundationTests/Client.lean": {"foundationsTests", "foundationsAudit"},
    "tests/foundations/audit/Other.lean": {"foundationsTests", "foundationsAudit"},
    "tests/relational/audit/Traversal.lean": {"relationalAudit"},
    "tests/relational/audit/check.py": {"relationalAudit"},
    "tests/relational/bench/bench.py": {"relationalBenchmark"},
    "tests/relational/bench/Bench.lean": {"relationalBenchmark"},
    "tests/relational/differential/Runner.in": {"relationalDifferential"},
    "tests/relational/differential/inputs.json": {"relationalDifferential"},
    "tests/relational/differential/compare.py": {"relationalDifferential"},
    "tests/foundations/host/check.py": {"foundationsAudit"},
    "packages/belay-relational/BelayRelational/Order.lean": {"relational"},
    "tests/relational/RelationalTests/Client.lean": {"relationalTests"},
    "packages/belay-core/Belay/Core.lean": {"core"},
    "packages/belay-sqlite-model/Belay/Sqlite/Model/Catalog/DatabaseData.lean": {"model"},
    "packages/belay-sqlite-model/Belay/Sqlite/Model/Codec.lean": {"model"},
    "tests/model/Programs/Clock/ClockExamples.lean": {"modelExamples"},
    "packages/belay/Belay.lean": {"surface"}, "packages/belay/lakefile.lean": {"surface"},
    "packages/belay-sqlite-text/Belay/Sqlite/Frontend/Grammar/Parse.lean": {"text"},
    "packages/belay-sqlite-text/lakefile.lean": {"text"},
    "packages/belay-sqlite-native/lakefile.lean": {"nativeLibrary"},
    "packages/belay-sqlite-native/Belay/Sqlite/Native.lean": {"nativeLibrary"},
    "tests/native-import/Main.lean": {"nativeConsumer"},
    **{f"parser/input.{suffix}": set() for suffix in ("py", "c", "h", "y", "json")},
    "parser/generated/parsers/0123456789abcdef/syntax.c": {"parser"},
    "parser/generated/tokenizers/0123456789abcdef/sqlite3_tokenizer.c": {"parser"}, "parser/generated/library_metadata.inc": {"parser"},
    "parser/generated/manifest.json": {"parser"},
    "parser/c-headers/string.h": {"parser"}, "parser/c-headers/stdio.h": {"parser"},
    "packages/verifier-conformance/VerifierConformance/Trace.lean": {"verifierConformance"},
    "packages/verifier-conformance/ConformanceRunner.lean": {"verifierConformance"},
    "packages/public-doc-tools/PublicDocSyntax.lean": {"docTools"},
    "belay/sqlite/sql_model.py": set(), "tests/test_input.py": set(),
    "tools/helper.py": set(), "Loose.lean": set(), "conformance/check.py": set(),
}
FIXED: dict[str, set[str]] = {
    **{f"packages/belay-sqlite-model/{name}": {"model"}
       for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
    **{f"tests/model/{name}": {"modelExamples"} for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
    **{f"packages/belay/{name}": {"surface"} for name in ("lake-manifest.json", "lean-toolchain")},
    **{f"packages/belay-sqlite-text/{name}": {"text"} for name in ("lake-manifest.json", "lean-toolchain", "c/parser_shim.c")},
    **{f"packages/belay-sqlite-native/{name}": {"nativeLibrary"} for name in ("lake-manifest.json", "lean-toolchain", "image.c")},
    **{f"tests/native-import/{name}": {"nativeConsumer"} for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
    **{f"parser/{name}": {"parser"} for name in (
        "library.c", "library.h", "runtime.h", "tokenizer.c", "library_prefix.h", "library_tokenizer.c",
        "library_parser.c", "library_grammar.c")},
    "tests/foundations/audit/Runtime.lean": {"foundationsTests", "foundationsAudit", "relationalTrust"},
    "tests/relational/trust.py": {"relationalTrust"},
    "packages/belay-relational/spec/Signatures.md": {"relationalAudit"},
    "tests/relational/RelationalTests.lean": {"relationalTests"},
    **{f"tests/relational/{name}": {"relationalTests"} for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
    **{f"tests/foundations/{name}": {"foundationsTests", "foundationsAudit"}
       for name in ("lakefile.toml", "lake-manifest.json")},
    "tests/foundations/lean-toolchain": {"foundationsTests"},
    **{name: {"rootPackage"} for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "BelayRoot.lean")},
    **{f"packages/{folder}/{name}": {attribute} for folder, attribute in PACKAGES.items()
       for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")},
}
# The Foundations audit consumes the pin and rebuilds from source.
FIXED["lean-toolchain"].add("foundationsAudit")
for required in ("lakefile.toml", "lake-manifest.json"):
    FIXED[f"packages/belay-foundations/{required}"].add("foundationsAudit")
PARENTS: tuple[str, ...] = (".", "tests/relational/audit", "tests/relational/bench", "tests/relational/differential",
           "tests/relational/RelationalTests", "tests/foundations", "parser", "belay/sqlite", "tests", "tests/model", "tests/native-import", "tools",
           "packages/belay-sqlite-native",
           "conformance", "packages/belay-sqlite-model", "packages/belay-sqlite-model/Belay/Sqlite/Model",
           "packages/belay", "packages/belay-sqlite-text", "packages/belay-sqlite-text/Belay/Sqlite",
           *(f"packages/{folder}" for folder in PACKAGES),
           "packages/verifier-conformance/VerifierConformance")
IGNORED: tuple[str, ...] = (".git", ".jj", ".lake", "build", "dist", "__pycache__")
