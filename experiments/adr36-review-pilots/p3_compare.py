"""Compare two outputs of `p3_declaration_values.lean`: python3 p3_compare.py BEFORE AFTER."""

from pathlib import Path
import sys


def load(path: str) -> dict[str, list[str]]:
    """The kind, type hash and value hash of each declaration."""
    rows = (line.split("\t") for line in Path(path).read_text().splitlines())
    return {row[0]: row[1:] for row in rows}


def main(before_path: str, after_path: str) -> None:
    """Print the counts and each difference."""
    before, after = load(before_path), load(after_path)
    both = sorted(before.keys() & after.keys())
    print(f"declarations before: {len(before)}, after: {len(after)}, in both: {len(both)}")
    print(f"definitions with a value in both: {sum(before[n][2] != '-' for n in both)}")
    for label, index in (("kind", 0), ("type", 1), ("value", 2)):
        changed = [n for n in both if before[n][index] != after[n][index]]
        print(f"{label} differs: {len(changed)}")
        for name in changed:
            print(f"  ~ {name}")
    for label, names in (("only before", before.keys() - after.keys()), ("only after", after.keys() - before.keys())):
        print(f"{label}: {len(names)}")
        for name in sorted(names):
            print(f"  {name}  ({(before | after)[name][0]})")


if __name__ == "__main__":
    main(*sys.argv[1:])
