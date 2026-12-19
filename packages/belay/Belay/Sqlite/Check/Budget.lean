import Belay.Sqlite.Tactics.SearchBudget

set_option doc.verso true

/-! The checker limits the size of candidate data and replay scripts.
It reserves part of the search budget for shrinking and explaining counterexamples. -/

namespace Belay.Sqlite.Check

open Lean Elab Term

/-- A value that the background checker computes has at most this many nodes as a term. It holds
an application schema of 6 tables, 8 indexes and 5 triggers (about 9,600 nodes) with rows. Larger
values can use the explicit witness API instead of the convenience checker. -/
def maxDataNodes : Nat := 65536

/-- A value that the background checker computes has at most this many literal bytes. -/
def maxLiteralBytes : Nat := 65536

/-- Native replay translation receives at most this many UTF-8 bytes of proposed SQL. -/
def maxReplayBytes : Nat := 16384

/-- The default time limit, in milliseconds, of the compiled work of one check: the screen, the
generation of candidates and the data. -/
def defaultTimeLimit : Nat := 10000

/-- The default finite reduction depth permits small GROUP observations. Each checking
operation can choose another positive depth; zero disables it. -/
def defaultRecursionLimit : Nat := 4000

/-- The shrinking of a witness may use half of the budget that is left. A refutation that is certified and
replayed before the shrinking stays when the shrinking uses its half. -/
def shrinkShare : Share := ⟨1, 2⟩

/-- The explanation of a refutation may use nine tenths of the budget that is left. The rest stays for the end
of the operation, so an explanation that runs out of its share does not lose the refutation. -/
def explanationShare : Share := ⟨9, 10⟩

end Belay.Sqlite.Check
