"""Read declaration fingerprints and create, verify or diagnose preservation manifests."""

import argparse
from collections.abc import Callable
import json
from pathlib import Path
import re
import sys

from tools.declaration_fingerprints import (
    Manifest, Row, build_manifest, compute_digest, diff_fingerprints, parse_row,
    string, strings, verify_against_manifest,
)


def read_rows(path: Path) -> list[Row]:
    """Report the file and line of an invalid fingerprint."""
    rows: list[Row] = []
    with path.open(encoding="utf-8") as source:
        for index, line in enumerate(source, 1):
            try:
                rows.append(parse_row(json.loads(line)))
            except ValueError as error:
                raise ValueError(f"{path}:{index}: {error}") from error
    return rows


def sha256(value: object) -> str:
    """Require the lowercase hex encoding used in the Nix digest file."""
    if not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError("Expected 64 lowercase hex digits")
    return value


def read_manifest(path: Path) -> Manifest:
    """Validate the version and permission lists before applying a manifest."""
    data: object = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or type(data.get("formatVersion")) is not int or data["formatVersion"] != 1:
        raise ValueError(f"{path}: expected manifest formatVersion 1")
    def field[T](name: str, validate: Callable[[object], T]) -> T:
        """Attach the manifest path and field name to validation errors."""
        try:
            return validate(data.get(name))
        except ValueError as error:
            raise ValueError(f"{path}: {name}: {error}") from error

    return Manifest(formatVersion=1, baseRevision=field("baseRevision", string), digest=field("digest", sha256),
                    newlyHidden=field("newlyHidden", strings), movedToExamples=field("movedToExamples", strings),
                    newlyAdded=field("newlyAdded", strings))


def main(argv: list[str] | None = None) -> int:
    """Run one preservation operation and return its process exit status."""
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for flag in ("write-manifest", "verify", "diff"):
        modes.add_argument("--" + flag, action="store_true")
    for flag in ("fingerprints", "manifest", "output", "before", "after"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--base-revision")
    parser.add_argument("--digest", nargs="?", const="", metavar="HEX")
    for flag in ("newly-hidden", "moved-to-examples", "newly-added"):
        parser.add_argument("--" + flag, nargs="+", default=[])
    args = parser.parse_args(argv)
    try:
        if args.digest is not None and (args.verify or args.diff or bool(args.digest) != args.write_manifest):
            parser.error("Use --digest HEX with --write-manifest, or --digest alone with --fingerprints")
        if args.diff:
            if not args.before:
                parser.error("--diff requires --before PATH")
            if not args.after:
                parser.error("--diff requires --after PATH")
            manifest = read_manifest(args.manifest) if args.manifest else None
            diff = diff_fingerprints(read_rows(args.before), read_rows(args.after), manifest)
            for row in diff["added"]:
                print(f"added {row.userName} ({row.package}, {row.visibility})")
            for row in diff["removed"]:
                print(f"removed {row.userName} ({row.package}, {row.visibility})")
            for change in diff["changed"]:
                print(f"changed {change['userName']}: {', '.join(change['fields'])}")
            return int(any(diff.values()))
        if args.write_manifest:
            if not args.base_revision:
                parser.error("--write-manifest requires --base-revision REV")
            if not args.output:
                parser.error("--write-manifest requires --output PATH")
            if args.digest:
                try:
                    digest = sha256(args.digest)
                except ValueError as error:
                    parser.error(f"--digest: {error}")
            elif args.fingerprints:
                digest = compute_digest(read_rows(args.fingerprints))
            else:
                parser.error("--write-manifest requires --fingerprints PATH or --digest HEX")
            manifest = build_manifest(digest, args.base_revision, args.newly_hidden, args.moved_to_examples, args.newly_added)
            args.output.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        elif args.digest == "":
            if not args.fingerprints:
                parser.error("--digest requires --fingerprints PATH")
            print(compute_digest(read_rows(args.fingerprints)))
        elif args.verify:
            if not args.manifest:
                parser.error("--verify requires --manifest PATH")
            if not args.fingerprints:
                parser.error("--verify requires --fingerprints PATH")
            verify_against_manifest(read_rows(args.fingerprints), read_manifest(args.manifest))
        else:
            parser.error("Select an operation and supply its input files")
    except (ValueError, OSError) as error:
        print(error, file=sys.stderr)
        if args.verify:
            print("Run --diff with the base and current fingerprints to inspect changes.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
