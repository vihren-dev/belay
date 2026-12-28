# Paired build and replay baseline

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
| Clean library | 8.542 | 540,284 | 27 |
| Warm library | 0.188 | 118,308 | 0 |
| Clean clients | 6.947 | 520,248 | 22 |
| Warm clients | 0.199 | 120,492 | 0 |
| Warehouse model comment | 0.993 | 506,976 | 1 |
| Card model comment | 0.993 | 510,864 | 1 |
| Paired replay | 0.485 | 61,760 | 0 |

No proof edits or manual intervention were needed to rebuild after the
two comment edits. That measures invalidation only. The experiment did
not time proof repair after a change to the model's semantics.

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
