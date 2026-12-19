# Verification by change and event

Created 2026-12-19. DONE 2026-12-19.
See the [task](20261219-verification.task.md), [CI guide](../docs/development/ci.md),
[selector](../tests/ci_scope.py), [recipes](../justfile) and
[report targets](../tests/verification.nix).

The baseline at main 29d57a1f has 25 regular Nix suites. Its cached SELECT
report alone records 743.894 seconds for 47 tests. These are suite times,
not the elapsed time of a parallel build.

The new [tier selector](../tests/verification.nix) lives outside
build-support because each surface suite reads every Nix file there.
Both tier report builds reused the baseline Nix suite paths. The PR
baseline selects 6 suites with 468.473 seconds of recorded suite time
out of 5,444.055 seconds. Nightly selects 24 and adds the scheduled
writers separately. The release tag runs both native checks and the
independent Verdict workflow. Mutation jobs require manual opt-in.

Review now pins the common ancestor and head of a PR. The review
identified stale documentation and a potential collision between the
main and nightly Nix cache keys. The two events now use distinct keys.

## Verification

On revision `1701024502eb`, the warm Linux runs took 41 seconds for
`just test-pr` and 43 seconds for `just test-full`. Both ran the same
fresh source checks and reused the Nix suites. This comparison does
not measure cold builds. The locked verdict and scheduled writers
passed. All 98 host Nix tests passed in 719 seconds including the clean
local build and the test that injects a failing pytest assertion.

[CI on the implementation](https://github.com/vihren-dev/belay/actions/runs/50472985719)
selected full verification because the workflow changed. The Linux job
passed in 4m28s. The [locked verdict](https://github.com/vihren-dev/belay/actions/runs/50472985761)
passed in 4m45s. The macOS job reported the PR skip. The mutation matrix
did not start. The hosted time target for ordinary PRs and native tag
execution remain to be measured after rollout.
