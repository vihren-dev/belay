import RelationalTests.Solution
import Lean.Data.Json

/-! Run this benchmark in the interpreter on each invocation, after the cached checks. -/
set_option maxHeartbeats 8000000

#eval show IO Unit from do
  for seed in [:6] do
    let xs := (Array.range 65536).map fun i =>
      if i%7 == 0 then none else some (Int.ofNat ((seed+i)%100))
    let start ← IO.monoNanosNow
    let out := Solve.windows 8191 xs
    let last := out.back!
    let stop ← IO.monoNanosNow
    IO.println (Lean.toJson (out.size, last.1, last.2, stop-start)).compress
