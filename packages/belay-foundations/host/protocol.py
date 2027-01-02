"""Finite job descriptions and the v1 wire protocol shared with Host.lean."""

from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from typing import Literal

MAX_MESSAGE = 1 << 20
"""Cap each request and reply at 1 MiB so a stalled peer cannot exhaust the supervisor's buffers."""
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
        names = "nodes", "generated", "fanout", "wall_ms", "memory_bytes"
        for name, value in zip(names, values, strict=True):
            if type(value) is not int or not 0 <= value < 2**63:
                minimum = 1 if name in ("wall_ms", "memory_bytes") else 0
                raise ValueError(f"invalid limits. Set {name} to an integer from {minimum} to {2**63 - 1}.")
        if not self.wall_ms or not self.memory_bytes:
            name = "wall_ms" if not self.wall_ms else "memory_bytes"
            raise ValueError(f"missing hard limit. Set {name} to an integer from 1 to {2**63 - 1}.")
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
            raise ValueError(f"oversized request for {self.stage} ({len(message)} bytes). "
                             f"Shorten the job or candidate to fit the {MAX_MESSAGE}-byte message limit.")
        return message

    def parse(self, data: bytes) -> Reply:
        """Reject stale, malformed, over-budget or unauthorized output."""
        role = "worker" if self.stage == "search" else "checker"
        if len(data) > MAX_MESSAGE or not data.endswith(b"\n"):
            raise ValueError(f"incomplete or oversized reply from {role} ({len(data)} bytes). "
                             f"End the reply with LF and send at most {MAX_MESSAGE} bytes.")
        header = self.header()
        if not data.startswith(header):
            raise ValueError(f"wrong job, stage or attempt in {role} header. "
                             "Echo the four header lines from this request.")
        parts = data[len(header):-1].decode().split("\n")
        if len(parts) != 5:
            raise ValueError(f"wrong reply length from {role} ({len(parts)} fields). "
                             "Send three counters, status and payload after the header.")
        nodes, generated, fanout, status, payload = parts
        names = "nodes", "generated", "fanout"
        for name, counter, limit in zip(names, parts[:3], self.job.limits.fields()[:3], strict=True):
            if (not counter.isascii() or not counter.isdecimal()
                    or len(counter) > 19 or int(counter) > int(limit)):
                raise ValueError(f"invalid work accounting from {role}. Report {name} as up to "
                                 f"19 ASCII digits with a value from 0 to {limit}.")
        allowed = ("candidate", "unknown") if self.stage == "search" else ("yes", "no", "unknown")
        if status not in allowed:
            raise ValueError(f"unauthorized result from {role}. Set status to one of {', '.join(allowed)}.")
        field("payload", payload)
        return Reply(int(nodes), int(generated), int(fanout), status, payload)
