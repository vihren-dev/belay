"""Finite job descriptions and the v1 wire protocol shared with Host.lean."""

from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from typing import Literal

MAX_MESSAGE = 1 << 20
VERSION = "belay-host/1"
Stage = Literal["search", "check"]
Verdict = Literal["yes", "no", "unknown"]


@dataclass(frozen=True)
class Limits:
    """Cooperative search budgets followed by mandatory host budgets."""

    nodes: int
    generated: int
    fanout: int
    wall_ms: int
    memory_bytes: int

    def fields(self) -> tuple[str, ...]:
        """Keep all wire integers unsigned and bounded even on input."""
        values = self.nodes, self.generated, self.fanout, self.wall_ms, self.memory_bytes
        if any(type(n) is not int or not 0 <= n < 2**63 for n in values):
            raise ValueError("invalid limits")
        if not self.wall_ms or not self.memory_bytes:
            raise ValueError("missing hard limit")
        return tuple(map(str, values))


def field(name: str, value: str) -> bytes:
    """Bound intermediate allocations before encoding a single field."""
    if not value:
        raise ValueError(f"{name} is empty. Supply a nonempty encoded value.")
    if len(value) >= MAX_MESSAGE:
        raise ValueError(f"{name} is too long. Use fewer than {MAX_MESSAGE} UTF-8 bytes.")
    for char, label in (("\r", "CR"), ("\n", "LF"), ("\0", "NUL")):
        if char in value:
            raise ValueError(f"{name} contains {label}. Remove or escape it before sending.")
    encoded = value.encode()
    if len(encoded) >= MAX_MESSAGE:
        raise ValueError(f"{name} is too long. Use fewer than {MAX_MESSAGE} UTF-8 bytes.")
    return encoded + b"\n"


@dataclass(frozen=True)
class Job:
    """The restart point. External readings belong in initial inputs or events."""

    build: str
    contract: str
    initial: str
    root: str
    events: str
    evidence: str
    observation: str
    claim: str
    limits: Limits

    def encode(self) -> bytes:
        """Hash and replay this exact byte sequence on every attempt."""
        data = bytearray()
        names = ("build", "contract", "initial", "root", "events", "evidence", "observation",
                 "claim", "nodes", "generated", "fanout", "wall_ms", "memory_bytes")
        values = (self.build, self.contract, self.initial, self.root, self.events,
                  self.evidence, self.observation, self.claim, *self.limits.fields())
        for name, value in zip(names, values, strict=True):
            data.extend(field(name, value))
            if len(data) > MAX_MESSAGE:
                raise ValueError(f"Job exceeds {MAX_MESSAGE} bytes at {name}. Shorten the job.")
        return bytes(data)


@dataclass(frozen=True)
class Adapter:
    """Trusted registration. The predicate checks local reconstruction support."""

    build: str
    worker: tuple[str, ...]
    checker: tuple[str, ...]
    reconstructible: Callable[[Job], bool]


@dataclass(frozen=True)
class Reply:
    """Only parse a complete reply after successful supervised exit."""

    nodes: int
    generated: int
    fanout: int
    status: str
    payload: str


@dataclass(frozen=True)
class Request:
    """A phase-specific message correlated with an exact job and fresh attempt."""

    stage: Stage
    attempt: str
    job: Job
    candidate: str = ""

    def header(self) -> bytes:
        """Keep identity separate from authentication by the dedicated pipe."""
        identity = sha256(self.job.encode()).hexdigest()
        return (field("version", VERSION) + field("stage", self.stage)
                + field("identity", identity) + field("attempt", self.attempt))

    def encode(self) -> bytes:
        """A candidate is data in a fixed position, never a command or path."""
        suffix = field("candidate", self.candidate) if self.stage == "check" else b"\n"
        message = self.header() + self.job.encode() + suffix
        if len(message) > MAX_MESSAGE:
            raise ValueError("oversized request")
        return message

    def parse(self, data: bytes) -> Reply:
        """Reject stale, malformed, over-budget or unauthorized output."""
        if len(data) > MAX_MESSAGE or not data.endswith(b"\n"):
            raise ValueError("incomplete or oversized reply")
        header = self.header()
        if not data.startswith(header):
            raise ValueError("wrong job, stage or attempt")
        parts = data[len(header):-1].decode().split("\n")
        if len(parts) != 5:
            raise ValueError("wrong reply length")
        nodes, generated, fanout, status, payload = parts
        for counter, limit in zip(parts[:3], self.job.limits.fields()[:3], strict=True):
            if (not counter.isascii() or not counter.isdecimal()
                    or len(counter) > 19 or int(counter) > int(limit)):
                raise ValueError("invalid work accounting")
        allowed = ("candidate", "unknown") if self.stage == "search" else ("yes", "no", "unknown")
        if status not in allowed:
            raise ValueError("unauthorized result")
        field("payload", payload)
        return Reply(int(nodes), int(generated), int(fanout), status, payload)
