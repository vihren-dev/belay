# Stack syntax check

Created 2026-12-21. IN PROGRESS.

See the [task](20261221-stack-python.task.md). The Check workflow
selects Python 3.14 before compiling sources on intermediate stack
PRs. The setup action uses a pinned commit. Development checks cover
CI routing and workflow guards, documentation and Python compilation.
The independent Verdict workflow is unchanged.

Claude reviewed the workflow change against main. The regression test
now compares the selected version with the interpreter running the
source suite, so a change to the pinned shell flags version drift.
