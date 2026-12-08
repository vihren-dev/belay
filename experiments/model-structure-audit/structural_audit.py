"""Measure Lean package file sizes, split clones, directory cycles and commit co-changes.

Usage: python3 experiments/model-structure-audit/structural_audit.py [--rev REVISION] [--out PATH]
"""

from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tomllib

from graph_metrics import (
    SUBPROCESS_TIMEOUT_SECONDS,
    extract_revision_tree,
    propagation_cost,
    scc_code_by_file,
    scc_totals,
    tarjan_sccs,
    team_of,
)

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.MULTILINE)
"""Header import lines across plain and `module` Lean files."""

STRUCTURAL_RE = re.compile(
    r"^\s*(?:module\b|(?:public\s+)?(?:meta\s+)?import\b|namespace\b|end\b|open\b|set_option\b|variable\b|"
    r"(?:@\[expose\]\s+)?(?:public\s+)?section\b)"
)
"""Non-blank structural lines counted separately from declaration bodies."""

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:def|abbrev|theorem|inductive|structure|class|instance|opaque|axiom)\b"
)
"""Top-level non-example declaration starters in Lean source files."""

GENERIC_STEMS = frozenset({"Basic", "Defs", "Types", "Laws", "Examples", "ExampleSupport", "Helpers", "Init", "Main"})
"""Generic file stems excluded when counting domain names split across multiple team directories."""

PACKAGES = ("belay-sqlite-model", "belay", "belay-sqlite-text", "verifier-conformance", "public-doc-tools")
"""First-party Lean packages under `packages/`."""

COMMIT_WINDOW = 196
"""Number of recent Lean-touching commits sampled for co-change and manifest-edit rates."""


def audit_repository(repo_root: Path, revision: str) -> dict[str, object]:
    """Collect package sizes, model distributions, directory cycles and commit co-changes at `revision`."""
    with extract_revision_tree(repo_root, revision, ("packages", "tests")) as (commit_id, root):
        pkg_files = {pkg: sorted((root / "packages" / pkg).rglob("*.lean")) for pkg in PACKAGES}
        all_pkg_files = [p for files in pkg_files.values() for p in files]
        test_files = sorted((root / "tests").rglob("*.lean"))
        structural_lines = sum(
            1 for p in all_pkg_files for line in p.read_text().splitlines() if STRUCTURAL_RE.match(line)
        )
        pkg_totals = {pkg: scc_totals(files) for pkg, files in pkg_files.items()}
        all_pkg_totals = scc_totals(all_pkg_files)
        test_totals = scc_totals(test_files)

        model_base = root / "packages/belay-sqlite-model"
        model_sub = model_base / "Belay/Sqlite/Model"
        model_files = pkg_files["belay-sqlite-model"]
        code_by_path = scc_code_by_file(model_files)
        per_file_code = [code_by_path[str(p.resolve())] for p in model_files]
        per_file_decls: list[int] = []
        stems_to_subdirs: dict[str, set[str]] = defaultdict(set)
        mod_to_team: dict[str, str] = {}
        mod_imports: dict[str, list[str]] = {}

        for path in model_files:
            text = path.read_text()
            per_file_decls.append(sum(1 for line in text.splitlines() if DECL_RE.match(line)))
            mod = ".".join(path.relative_to(model_base).with_suffix("").parts)
            mod_imports[mod] = IMPORT_RE.findall(text)
            if path.is_relative_to(model_sub) and len(path.relative_to(model_sub).parts) >= 2:
                rel_parts = path.relative_to(model_sub).parts
                mod_to_team[mod] = team_of(rel_parts)
                subdir = "/".join(rel_parts[:-1])
                if path.stem not in GENERIC_STEMS and not path.stem.endswith("Examples"):
                    stems_to_subdirs[path.stem].add(subdir)

        lake_cfg = tomllib.loads((model_base / "lakefile.toml").read_text())
        core_lib = next(entry for entry in lake_cfg["lean_lib"] if entry["name"] == "Belay.Sqlite.Model")
        model_root_totals = scc_totals([model_base / "Belay/Sqlite/Model.lean"])
        model_ex_totals = scc_totals(
            [p for p in model_files if p.stem.endswith("Examples") or p.stem == "ExampleSupport"]
        )
        vc_ex_totals = scc_totals([
            p for p in pkg_files["verifier-conformance"] if p.stem.endswith("Examples") or p.stem == "QueryOutputs"
        ])
        split_clones = {stem: sorted(dirs) for stem, dirs in stems_to_subdirs.items() if len(dirs) >= 2}
        split_clone_files = sum(
            1 for p in model_files
            if p.is_relative_to(model_sub) and len(p.relative_to(model_sub).parts) >= 2 and p.stem in split_clones
        )

    team_nodes = sorted(set(mod_to_team.values()))
    team_edges_set: dict[str, set[str]] = defaultdict(set)
    for mod, imps in mod_imports.items():
        src_dir = mod_to_team.get(mod)
        if src_dir is not None:
            for imp in imps:
                dst_dir = mod_to_team.get(imp)
                if dst_dir is not None and dst_dir != src_dir:
                    team_edges_set[src_dir].add(dst_dir)
    team_edges = {k: sorted(v) for k, v in team_edges_set.items()}

    log_out = subprocess.check_output(
        ["jj", "--no-pager", "--ignore-working-copy", "log",
         "-r", f"ancestors({commit_id}, 600) & ~empty()",
         "--no-graph", "-T", 'commit_id ++ "\n" ++ diff.files().map(|f| f.path()).join("\n") ++ "\n---\n"'],
        cwd=repo_root, text=True, timeout=SUBPROCESS_TIMEOUT_SECONDS,
    )
    lean_commits = multi_2 = multi_4 = lake_edits = 0
    for block in log_out.split("\n---\n"):
        lines = [ln.strip() for ln in block.splitlines() if ln.strip()]
        paths = lines[1:] if len(lines) > 1 else []
        if not any(p.endswith(".lean") for p in paths) or lean_commits >= COMMIT_WINDOW:
            continue
        lean_commits += 1
        lake_edits += int("packages/belay-sqlite-model/lakefile.toml" in paths)
        touched = {
            team_of(Path(p).relative_to("packages/belay-sqlite-model/Belay/Sqlite/Model").parts)
            for p in paths if p.startswith("packages/belay-sqlite-model/Belay/Sqlite/Model/") and p.endswith(".lean")
        }
        multi_2 += int(len(touched) >= 2)
        multi_4 += int(len(touched) >= 4)

    sccs = [c for c in tarjan_sccs(team_nodes, team_edges) if len(c) > 1]
    return {
        "revision": commit_id,
        "packages": pkg_totals,
        "packagesTotal": all_pkg_totals,
        "testsTotal": test_totals,
        "packagesStructuralLines": structural_lines,
        "modelRoot": model_root_totals,
        "modelExamples": model_ex_totals,
        "conformanceExamples": vc_ex_totals,
        "modelFileStats": {
            "medianCodeLines": int(statistics.median(per_file_code)),
            "medianDeclarations": int(statistics.median(per_file_decls)),
            "atMostTwoDeclarationsSharePct": round(100.0 * sum(d <= 2 for d in per_file_decls) / len(per_file_decls), 1),
            "splitCloneNames": len(split_clones),
            "splitCloneFiles": split_clone_files,
            "coreRootsCount": len(core_lib["roots"]),
            "coreGlobsCount": len(core_lib["globs"]),
            "modelRootDirectImports": len(mod_imports["Belay.Sqlite.Model"]),
        },
        "teamDirectoryGraph": {
            "teamCount": len(team_nodes),
            "nonTrivialSccs": sorted(sccs, key=len, reverse=True),
            "propagationCostPct": propagation_cost(set(team_nodes), team_edges),
        },
        "commitHistoryWindow": {
            "leanCommits": lean_commits,
            "touchAtLeast2TeamsPct": round(100.0 * multi_2 / max(lean_commits, 1), 1),
            "touchAtLeast4TeamsPct": round(100.0 * multi_4 / max(lean_commits, 1), 1),
            "modelLakefileEditsPct": round(100.0 * lake_edits / max(lean_commits, 1), 1),
        },
    }


def main(arguments: list[str]) -> int:
    """Parse `--rev` and `--out`, run the structural audit, and write JSON."""
    options = {arguments[i]: arguments[i + 1] for i in range(0, len(arguments) - 1, 2) if arguments[i].startswith("--")}
    report = audit_repository(Path(__file__).resolve().parents[2], options.get("--rev", "@-"))
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if "--out" in options:
        out = Path(options["--out"])
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(rendered)
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
