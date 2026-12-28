import FoundationTests.Benchmark
import BelayFoundations.Host

set_option doc.verso true

open BelayFoundations.Host

/-- Run all 20 nonempty prefixes as a single measurement under the supervisor.
Only return data. Correctness is checked by the benchmark module's guards and
the independent direct enumeration in the consumer suite. -/
def main : IO Unit := serve (search fun j =>
  if j.limits.nodes == 1000 && j.limits.generated == 64 && j.limits.fanout == 64 then
    ({}, .candidate (Benchmark.report.replace "\n" "\\n"))
  else
    ({}, .unknown "unexpected benchmark limits"))
