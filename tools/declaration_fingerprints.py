"""Validate and compare the declaration inventory used by the preservation gate."""

from collections import defaultdict
from collections.abc import Iterable
from dataclasses import asdict, dataclass, fields, replace
import hashlib
import json
from typing import TypedDict


EXAMPLES_PACKAGE: str = "belay-sqlite-model-examples"
"""The destination package for declarations moved to examples."""
VALID_VISIBILITIES: tuple[str, ...] = ("private", "exported")
"""Visibility labels emitted by the exporter."""
VALID_ORIGINS: tuple[str, ...] = ("authored", "generated")
"""Source classifications emitted by the exporter."""
VALID_KINDS: tuple[str, ...] = ("axiom", "def", "theorem", "opaque", "quot", "inductive", "constructor", "recursor")
"""Lean constant kinds represented in the inventory."""


@dataclass(frozen=True)
class Row:
    """One declaration as identified by its package, user name and compiler evidence."""

    userName: str
    package: str
    visibility: str
    origin: str
    kind: str
    normalizedTypeHash: str
    proofErasedValueHash: str | None
    constructorSignatures: tuple[tuple[str, str], ...]
    axioms: tuple[str, ...]


class Manifest(TypedDict):
    """The expected digest after applying the authorized changes to a base revision."""

    formatVersion: int
    baseRevision: str
    digest: str
    newlyHidden: list[str]
    movedToExamples: list[str]
    newlyAdded: list[str]


class Change(TypedDict):
    """Identify a changed declaration and the fields that differ."""

    userName: str
    fields: list[str]


class Diff(TypedDict):
    """Unexpected declarations and changes after applying manifest permissions."""

    added: list[Row]
    removed: list[Row]
    changed: list[Change]


def string(value: object) -> str:
    """Require a nonempty string for a name, label or hash."""
    if not isinstance(value, str) or not value:
        raise ValueError(f"Expected a nonempty string, got {value!r}")
    return value


def strings(value: object) -> list[str]:
    """Require a JSON array of nonempty strings."""
    if not isinstance(value, list):
        raise ValueError(f"Expected a string array, got {value!r}")
    return [string(item) for item in value]


def parse_row(value: object) -> Row:
    """Reject missing, unknown or malformed fields before computing the digest."""
    if not isinstance(value, dict) or set(value) != {f.name for f in fields(Row)}:
        raise ValueError("Expected the nine declaration fingerprint fields")
    for field, choices in (
        ("visibility", VALID_VISIBILITIES), ("origin", VALID_ORIGINS),
        ("kind", VALID_KINDS),
    ):
        if value[field] not in choices:
            raise ValueError(f"Invalid {field}: {value[field]!r}")
    pairs = value["constructorSignatures"]
    if not isinstance(pairs, list) or not all(isinstance(p, list) and len(p) == 2 for p in pairs):
        raise ValueError("Expected constructorSignatures to contain name and hash pairs")
    body = value["proofErasedValueHash"]
    return Row(string(value["userName"]), string(value["package"]), value["visibility"],
               value["origin"], value["kind"], string(value["normalizedTypeHash"]),
               None if body is None else string(body), tuple((string(n), string(h)) for n, h in pairs),
               tuple(strings(value["axioms"])))


def canonical(row: Row) -> str:
    """Encode all fields as one compact, key-sorted JSON record."""
    return json.dumps(asdict(row), ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def compute_digest(rows: Iterable[Row]) -> str:
    """Hash sorted UTF-8 records with one LF terminator per record, including duplicates."""
    digest = hashlib.sha256()
    records = ((r.userName, r.package, r.visibility, r.origin, r.kind, canonical(r)) for r in rows)
    for *_, line in sorted(records):
        digest.update((line + "\n").encode())
    return digest.hexdigest()


def apply_manifest_rewrites(rows: Iterable[Row], newly_hidden: Iterable[str],
                            moved_to_examples: Iterable[str]) -> list[Row]:
    """Rewrite authorized visibility and package fields after checking their source names."""
    hidden, moved = set(newly_hidden), set(moved_to_examples)
    result: list[Row] = []
    found_hidden: set[str] = set()
    found_moved: set[str] = set()
    for row in rows:
        if row.userName in hidden and row.visibility == "exported":
            found_hidden.add(row.userName)
            row = replace(row, visibility="private")
        if row.userName in moved:
            found_moved.add(row.userName)
            row = replace(row, package=EXAMPLES_PACKAGE)
        result.append(row)
    if hidden - found_hidden:
        raise ValueError(f"Missing exported declarations to hide: {sorted(hidden - found_hidden)}")
    if moved - found_moved:
        raise ValueError(f"Missing declarations to move: {sorted(moved - found_moved)}")
    return result


def build_manifest(before_rows: Iterable[Row], base_revision: str, newly_hidden: Iterable[str],
                   moved_to_examples: Iterable[str], newly_added: Iterable[str]) -> Manifest:
    """Record the digest of the rewritten baseline and the names that authorize changes."""
    hidden, moved, added = (sorted(set(names)) for names in (newly_hidden, moved_to_examples, newly_added))
    baseline = apply_manifest_rewrites(before_rows, hidden, moved)
    existing = {r.userName for r in baseline}.intersection(added)
    if existing:
        raise ValueError(f"New declarations already exist in the baseline: {sorted(existing)}")
    return Manifest(formatVersion=1, baseRevision=string(base_revision), digest=compute_digest(baseline),
                    newlyHidden=hidden, movedToExamples=moved, newlyAdded=added)


def verify_against_manifest(after_rows: Iterable[Row], manifest: Manifest) -> None:
    """Reject stale additions and any difference in the remaining declaration inventory."""
    rows = list(after_rows)
    added = set(manifest["newlyAdded"])
    missing = added.difference(r.userName for r in rows)
    if missing:
        raise ValueError(f"Missing newlyAdded declarations: {sorted(missing)}")
    actual = compute_digest(r for r in rows if r.userName not in added)
    if actual != manifest["digest"]:
        raise ValueError(f"Digest mismatch: expected {manifest['digest']}, got {actual}")


def diff_fingerprints(before_rows: Iterable[Row], after_rows: Iterable[Row],
                      manifest: Manifest | None = None) -> Diff:
    """Match identical rows first, then compare declarations that share a user name."""
    added_names: set[str] = set()
    if manifest:
        before_rows = apply_manifest_rewrites(before_rows, manifest["newlyHidden"], manifest["movedToExamples"])
        added_names.update(manifest["newlyAdded"])
    before: dict[str, list[Row]] = defaultdict(list)
    after: dict[str, list[Row]] = defaultdict(list)
    for row in before_rows:
        before[row.userName].append(row)
    observed_additions: set[str] = set()
    for row in after_rows:
        if row.userName in added_names:
            observed_additions.add(row.userName)
        else:
            after[row.userName].append(row)
    if missing := added_names - observed_additions:
        raise ValueError(f"Missing newlyAdded declarations: {sorted(missing)}")
    result = Diff(added=[], removed=[], changed=[])
    for name in sorted(before.keys() | after.keys()):
        old, new = sorted(before[name], key=canonical), sorted(after[name], key=canonical)
        for row in old.copy():
            if row in new:
                old.remove(row)
                new.remove(row)
        while old and new:
            left, right = min(((a, b) for a in old for b in new), key=pair_distance)
            different = [f.name for f in fields(Row) if getattr(left, f.name) != getattr(right, f.name)]
            result["changed"].append(Change(userName=name, fields=different))
            old.remove(left)
            new.remove(right)
        result["removed"].extend(old)
        result["added"].extend(new)
    return result


def pair_distance(pair: tuple[Row, Row]) -> tuple[int, int]:
    """Prefer a common package and visibility when a public and private declaration share a name."""
    left, right = pair
    identity = int(left.package != right.package) + int(left.visibility != right.visibility)
    changes = sum(getattr(left, f.name) != getattr(right, f.name) for f in fields(Row))
    return identity, changes
