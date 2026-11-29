"""Markdown helpers for the report that `steer.py` prints."""
from __future__ import annotations

from collections.abc import Iterable


def table(header: Iterable[str], rows: Iterable[Iterable[object]]) -> str:
    """A Markdown table."""
    head = list(header)
    lines = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    lines += ["| " + " | ".join(str(cell).replace("|", "\\|") for cell in row) + " |" for row in rows]
    return "\n".join(lines) + "\n"


def compact(per_version: dict[str, object]) -> str:
    """One value if all versions agree, else `version: value` pairs."""
    values = list(per_version.values())
    return str(values[0]) if all(value == values[0] for value in values) else \
        ", ".join(f"{version}: {value}" for version, value in per_version.items())
