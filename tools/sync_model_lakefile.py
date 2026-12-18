"""Synchronize the model library's explicit Lake globs with its Lean source files."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys
import tomllib

DEFAULT_LAKEFILE: Path = Path(__file__).resolve().parents[1] / "packages/belay-sqlite-model/lakefile.toml"
"""The model package manifest in this checkout."""
MODEL: str = "Belay.Sqlite.Model"
"""The library whose globs enumerate the model modules."""
CODEC_LIBRARY: str = "Belay.Sqlite.Model.Codec"
"""The separate codec library whose roots are excluded from the model globs."""
GLOBS: re.Pattern[str] = re.compile(
    r'''(?m)^[ \t]*globs[ \t]*=[ \t]*\[(?P<body>(?:[^\]"'#]|"(?:\\.|[^"\\])*"|'[^']*'|\#[^\n]*)*)\]'''
)
"""Match a Lake globs array of quoted module names, including TOML comments."""


def package_modules(package: Path) -> set[str]:
    """Collect module names relative to the package so Lake can find each source."""
    directory = package / "Belay"
    if not directory.is_dir():
        raise ValueError(f"{directory} is missing. Restore the package sources.")
    return {".".join(path.relative_to(package).with_suffix("").parts)
            for path in directory.rglob("*.lean") if path.is_file()}


def model_globs(package: Path, codec_roots: set[str]) -> list[str]:
    """Return all model sources in lexical order outside the codec library."""
    return sorted(name for name in package_modules(package) - codec_roots
                  if not name.startswith(CODEC_LIBRARY + "."))


def library_field(source: str, library: str, field: str) -> list[str]:
    """Read a string array from the named Lake library."""
    for entry in tomllib.loads(source).get("lean_lib", []):
        if entry.get("name") == library:
            values: object = entry.get(field)
            if isinstance(values, list) and all(isinstance(item, str) for item in values):
                return values
    raise ValueError(f"Set {field} to a string array in the {library} library.")


def globs_body(source: str) -> re.Match[str]:
    """Locate the model globs by checking which parsed library owns the matched array."""
    for match in GLOBS.finditer(source):
        probe = source[:match.start("body")] + '"@sync-probe"' + source[match.end("body"):]
        if library_field(probe, MODEL, "globs") == ["@sync-probe"]:
            return match
    raise ValueError(f"Put the {MODEL} globs in a globs = [...] field.")


def formatted_body(body: str, modules: list[str], newline: str) -> str:
    """Format one module per line and retain comments in their original order."""
    comments = re.findall(r'''(?:"(?:\\.|[^"\\])*"|'[^']*')|(\#[^\r\n]*)''', body)
    lines = ["", *("  " + comment for comment in comments if comment)]
    lines.extend(f"  {json.dumps(module, ensure_ascii=False)}," for module in modules)
    return newline.join([*lines, ""])


def differences(current: list[str], wanted: list[str]) -> list[str]:
    """Name missing, surplus and misplaced entries for the check diagnostic."""
    messages: list[str] = []
    actual, expected = Counter(current), Counter(wanted)
    for label, entries in [("missing", expected - actual), ("extra", actual - expected)]:
        if entries:
            messages.append(f"{label}: {', '.join(sorted(entries.elements()))}")
    for previous, following in zip(current, current[1:]):
        if previous > following:
            messages.append(f"out of order: {previous} precedes {following}")
            break
    return messages or ["the globs formatting differs"]


def sync(lakefile: Path, check: bool) -> int:
    """Check or update only the contents of the model library's globs array."""
    source = lakefile.read_bytes().decode("utf-8")
    roots = library_field(source, CODEC_LIBRARY, "roots")
    wanted = model_globs(lakefile.parent, set(roots))
    current = library_field(source, MODEL, "globs")
    match = globs_body(source)
    body = formatted_body(match["body"], wanted, "\r\n" if "\r\n" in source else "\n")
    if body == match["body"]:
        return 0
    if check:
        print(f"{lakefile}: {', '.join(differences(current, wanted))}. "
              "Run python3 tools/sync_model_lakefile.py"
              + ("" if lakefile == DEFAULT_LAKEFILE else f" --lakefile {lakefile}"), file=sys.stderr)
        return 1
    updated = source[:match.start("body")] + body + source[match.end("body"):]
    lakefile.write_bytes(updated.encode("utf-8"))
    return 0


def main() -> int:
    """Read the command options and report manifest errors with the file path."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lakefile", type=Path, default=DEFAULT_LAKEFILE, help="Lake manifest to synchronize")
    parser.add_argument("--check", action="store_true", help="report differences without writing")
    args = parser.parse_args()
    try:
        return sync(args.lakefile, args.check)
    except (OSError, ValueError) as error:
        print(f"{args.lakefile}: synchronization failed. {error} Check the manifest and package path.",
              file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
