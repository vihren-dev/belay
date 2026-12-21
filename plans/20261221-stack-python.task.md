# Use the project Python version for the stack syntax check

Created 2026-12-21. IN PROGRESS.

The new fast check failed on [#557](https://github.com/vihren-dev/belay/actions/runs/50764599563/job/156652081443).
The runner's Python rejected the type alias in the exporter test and
the generic function in the preservation tool. The development shell
accepts both. See the [stack policy](../docs/development/ci.md).

The intermediate Linux job must select the same Python minor version
as the project before compiling sources. Keep the Nix-free check and the
existing behavior on other scopes. Verify the step order, version,
platform and scope guards, and compile the affected files.
