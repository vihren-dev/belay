"""Validate and compare the declaration inventory used by the preservation gate."""

from collections import defaultdict
from collections.abc import Iterable
from dataclasses import asdict, dataclass, fields, replace
import hashlib
import json
from typing import TypedDict


MODEL_PACKAGE: str = "belay-sqlite-model"
"""The parent package for declarations moved to examples."""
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
    """The raw base digest and the changes to reverse in the current revision."""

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


def reverse_rewrites(rows: Iterable[Row], manifest: Manifest) -> list[Row]:
    """Recover parent rows and require evidence of each authorized change."""
    hidden, moved, added = set(manifest["newlyHidden"]), set(manifest["movedToExamples"]), set(manifest["newlyAdded"])
    missing_hidden, missing_moved, missing_added = hidden.copy(), moved.copy(), added.copy()
    result: list[Row] = []
    for row in rows:
        name = row.userName
        if name in added:
            missing_added.discard(name)
            continue
        if name in hidden and row.visibility == "private":
            missing_hidden.discard(name)
            row = replace(row, visibility="exported")
        if name in moved and row.package == EXAMPLES_PACKAGE:
            missing_moved.discard(name)
            row = replace(row, package=MODEL_PACKAGE)
        result.append(row)
    if missing_added:
        raise ValueError(f"Missing newlyAdded declarations: {sorted(missing_added)}")
    if missing_hidden:
        raise ValueError(f"Expected private newlyHidden declarations: {sorted(missing_hidden)}")
    if missing_moved:
        raise ValueError(f"Expected movedToExamples declarations in {EXAMPLES_PACKAGE}: {sorted(missing_moved)}")
    return result


def build_manifest(before_rows: Iterable[Row] | str, base_revision: str, newly_hidden: Iterable[str],
                   moved_to_examples: Iterable[str], newly_added: Iterable[str]) -> Manifest:
    """Record the raw parent digest and the names that authorize changes."""
    digest = before_rows if isinstance(before_rows, str) else compute_digest(before_rows)
    return Manifest(formatVersion=1, baseRevision=string(base_revision), digest=digest,
                    newlyHidden=sorted(set(newly_hidden)), movedToExamples=sorted(set(moved_to_examples)),
                    newlyAdded=sorted(set(newly_added)))


def verify_against_manifest(after_rows: Iterable[Row], manifest: Manifest) -> None:
    """Check that reversing the listed changes reproduces the parent digest."""
    actual = compute_digest(reverse_rewrites(after_rows, manifest))
    if actual != manifest["digest"]:
        raise ValueError(f"Digest mismatch: expected {manifest['digest']}, got {actual}")


def diff_fingerprints(before_rows: Iterable[Row], after_rows: Iterable[Row],
                      manifest: Manifest | None = None) -> Diff:
    """Compare raw parent rows with the current rows after reversing authorized changes."""
    before: dict[str, list[Row]] = defaultdict(list)
    after: dict[str, list[Row]] = defaultdict(list)
    if manifest:
        before_rows = list(before_rows)
        if compute_digest(before_rows) != manifest["digest"]:
            raise ValueError(f"Base fingerprints do not match the manifest for {manifest['baseRevision']}")
    for row in before_rows:
        before[row.userName].append(row)
    for row in reverse_rewrites(after_rows, manifest) if manifest else after_rows:
        after[row.userName].append(row)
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
