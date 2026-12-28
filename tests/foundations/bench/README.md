# Paired build and replay baseline

The [owner's Foundations task](../../../plans/20261228-foundations.task.md)
includes the [A11 measurement requirements](../../../packages/belay-foundations/spec/acceptance.md#a11--boundaries-and-cost)
and [Linux supervisor requirements](../../../packages/belay-foundations/spec/verification.md#f9--supervised-execution).
Use these optional local commands on demand when recording a new baseline.
They have no scheduled or CI invocation. Keep correctness checks in the
cacheable `foundationsTests` and `foundationsAudit` derivations. Local
measurements provide no evidence that those checks passed.

A Nix cache hit would return a previous machine's timings and skip the
clean builds, warm rebuilds and actual proof edits being measured. The
Nix build sandbox also lacks the user's delegated cgroup and systemd
manager required to apply limits and read memory peaks. The paired
command allows 420 seconds overall and 180 seconds per build. Every
runtime sample has a separate 30-second, 2 GiB ceiling. The proof
experiment below runs in a single 30-second, 2 GiB service.

Run from the repository root on Linux with delegated cgroup v2 memory
control, a user systemd instance, Python 3.11+, GNU time, Lean and Lake.

```sh
timeout 420 systemd-run --user --pipe --wait --collect \
  -p Delegate=memory -p DelegateSubgroup=control --working-directory="$PWD" \
  --setenv=PATH="$PATH" "$(command -v python3)" -B tests/foundations/bench/measure.py
```

The script takes three samples, each in a fresh copy of the same source snapshot.
The library builds first from scratch and then warm. The downstream package builds against
that library, followed by a warm downstream build with no changes. The
edit runs append one comment to each model in turn, rebuilding the
downstream package after each edit. All edits stay in the temporary copy.

The paired runtime measurement includes Lean startup, loading the built
consumers and printing the four traces as one bounded job. The supervisor
allows 30 seconds and 2 GiB with swap disabled. The finder allows 1,000
nodes, 64 generated answers per expansion and fan-out 64. The worker
returns measurement data only. The benchmark module checks the totals and
unresolved counts. The Original client checks each prefix against direct
enumeration. This experiment measures the total cost of the benchmark,
including reconstructing the previous prefix for each pair.

## Local measurements

Three-sample medians on an Intel Xeon E3-1275 v6 with Lean 4.36.0, while
other development work was running. Build memory is the largest process
RSS from GNU time. Runtime memory is the cgroup peak for the whole worker.
Rebuilds count new or rewritten project olean files.

| Measurement | Seconds | Peak KiB | Rebuilds |
| --- | ---: | ---: | ---: |
| Clean library | 13.181 | 526,688 | 27 |
| Warm library | 0.220 | 110,556 | 0 |
| Clean clients | 8.788 | 510,744 | 23 |
| Warm clients | 0.236 | 118,404 | 0 |
| Warehouse model comment | 1.507 | 501,460 | 1 |
| Card model comment | 1.343 | 498,532 | 1 |
| Paired replay | 0.503 | 57,068 | 0 |

The two comment edits measure invalidation. Neither required a proof edit.

## Proof repair after extracting the stock policy

Run this separate experiment from the same directory.

```sh
timeout 40 systemd-run --user --pipe --wait --collect \
  -p MemoryMax=2G -p MemorySwapMax=0 -p RuntimeMaxSec=30s -p TimeoutStopSec=200ms \
  --working-directory="$PWD" --setenv=PATH="$PATH" \
  "$(command -v python3)" -B tests/foundations/bench/repair.py
```

In a temporary source copy, the script builds the model and checks both
proof clients. It extracts the reservation guard `entry.available < amount`
into a reusable Boolean function `lacksStock` with the same decision.
It recompiles the model, checks the unchanged proofs, then adds the helper
to each affected simplification call and checks again. Neither theorem
statements nor library code change.

| Proof client | Broken theorems | Proof lines edited | Baseline | After extraction | Repaired |
| --- | ---: | ---: | ---: | ---: | ---: |
| LawsWarehouse | 3 | 3 | 1.876 s | 1.632 s | 1.195 s |
| TacticsWarehouse | 1 | 1 | 1.760 s | 1.943 s | 1.470 s |

The manual proof needed separate `simp` edits in `reserve_approved`,
`reserve_declined` and `reserve_insufficient`. The automated proof needed
one `checkSteps` edit in `conservation_auto`. Both repaired clients checked
without warnings. Times are one run of `lake env lean` per cell with
dependencies already built. The repair was scripted. The line counts
measure changes to proof source and give no estimate of human repair time.

## Replay results

Each pair lists reuse first and fresh execution second. The first-witness
columns give visits per nonempty prefix in prefix order. A dash indicates
that enumeration finished without a matching origin. Closure is the sum
of visits across that trace's prefixes.

| Trace | First witness with reuse | First witness from scratch | Closure | Unresolved |
| --- | --- | --- | ---: | ---: |
| Warehouse | 2, 2, – | 2, 2, – | 6 / 9 | 0 / 0 |
| Warehouse long | 2, 2, 1, 1, 1 | 2, 3, 3, 6, 6 | 19 / 31 | 0 / 0 |
| Cards | 1, 2, 2, 2, – | 1, 2, 3, 4, – | 18 / 40 | 0 / 0 |
| Cards long | 1, 3, 2, 1, 2, 1, 4 | 1, 3, 4, 4, 5, 5, 8 | 34 / 71 | 0 / 0 |
| All 20 prefixes | | | **77 / 151** | **0 / 0** |

All three runs returned the same per-prefix report. Reusing the previous
prefix saved 74 visits across the four traces, reproducing the earlier
study's totals. This count does not estimate a developer speedup.
