# Running a bounded attempt

Use Python 3.11+ on Linux. Register an immutable build, absolute worker and
checker commands, and a cheap trusted predicate for whether the installed
adapter can reconstruct this job. Trust the registration, local environment
and platform. A cgroup bounds a cooperating build that may hang, allocate
unexpectedly or produce a bad answer. It does not isolate malicious code.
The client must leave cgroup controls alone and avoid side effects.

```python
from pathlib import Path
from host import Adapter, Job, Limits, supervise

client = Adapter("ledger-v1", ("/opt/ledger", "search"), ("/opt/ledger", "check"),
                 lambda j: j.contract == "fee" and j.root == "vault")
job = Job("ledger-v1", "fee", "0", "vault", "2,10", "both", "balances", "sum=17",
          Limits(1000, 64, 64, 30000, 2 << 30))
result = supervise(client, job, Path("/sys/fs/cgroup/my-delegated-subtree"))
```

Put the package directory on the Python import path. The parent must be an
empty delegated cgroup v2 subtree with memory enabled and permission to
migrate children from the supervisor's group. Use page-aligned byte limits.
The fourth argument optionally polls a cheap, thread-safe cancellation flag.
A verdict of `unknown` carries a reason, phase, available accounting and
`restart`. Malformed or oversized descriptions have no restart job.
Retry explicitly with that job to retain the exact event prefix,
including external readings. Do not fetch new readings on reconstruction.

Each phase gets a separate fresh leaf with memory.max, memory.swap.max zero
and group OOM killing. A Python bootstrap waits for attachment before exec.
The supervisor remains outside the leaf, checks one monotonic deadline for
the entire attempt, drains at most 1 MiB plus one overflow byte, and kills
the tree via cgroup.kill even on normal exit. The deadline prevents
publication after expiry. Scheduling, kernel termination and cleanup add
latency. Peak accounting requires memory.peak. No sampling fallback exists.
Node, generation and fan-out budgets are cooperative search obligations.
Each phase reports its work and the supervisor also rejects excess counts.

## Wire contract

Build separate trusted search and check entry points with
`BelayFoundations.Host.serve` (see `tests/foundations/host/Client.lean`).
Use exact canonical data encodings. Each message consists of LF-terminated
UTF-8 lines with no embedded CR, LF or NUL. Each field is nonempty except
the final field of a search request. The complete request or response must
fit in 1 MiB. Both directions start with four lines.

1. `belay-host/1`
2. `search` or `check`
3. SHA-256 of the UTF-8 job fields with LF terminators in lowercase hex
4. A fresh attempt identifier, reused for checking

Requests append build, contract, initial inputs, root, events, evidence,
observation, claim, nodes, generated answers, fan-out, milliseconds, bytes
and finally candidate (empty in search). Responses append nodes, generated
answers, maximum fan-out, status and payload. Counters are unsigned decimal.
Search emits `candidate` with data. Validation checks the original proposition
using replay, admissibility or a proof, then emits `yes` or `no` with detail.
Both may return `unknown` with cause. Never evaluate candidate code or let
it select the checker. A zero exit and a complete active reply are required.

## A10

After building the Lean package run the portable checks from the repo root.

```sh
timeout 90 python3 -B -m unittest discover -s tests/foundations/host -v
```

For the full gate run in a private transient service with delegation.
Skipped hard-limit cases do not count as passing this gate.

```sh
timeout 90 systemd-run --user --pipe --wait --collect \
  -p Delegate=memory -p DelegateSubgroup=control --working-directory="$PWD" \
  --setenv=BELAY_TEST_DELEGATED=1 --setenv=PATH="$PATH" \
  "$(command -v python3)" -B -m unittest discover -s tests/foundations/host -v
```

The test prints peak excess and deadline overshoot for both phases. In a
local run at 64 MiB with a 128 MiB burst, both memory peaks equaled the cap.
At 300 ms, measured wall overshoot including cleanup was 2.05 ms in search
and 1.74 ms in validation. These are sample measurements, not guarantees.
