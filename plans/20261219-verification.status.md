# Verification by change and event

Created 2026-12-19. In progress.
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
