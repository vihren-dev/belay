import BelaySqlite

/-! A downstream client with no reference evaluator on its import path. -/

open BelaySqlite BelaySqlite.Cleanup Belay.Sqlite.Model

example (b dry : Bool) (rows : List Row) :
    play b (cleanup dry) (initial rows) = expected b dry rows :=
  cleanup_exact b rows _ dry

example (b : Bool) (rows : List Row) :
    play b retry (initial rows) = retried b rows :=
  retry_exact b rows _

#print axioms cleanup_exact
#print axioms retry_exact
#print axioms admission
#print axioms preserve
#print axioms resolve_controls
#print axioms resolve_count
#print axioms resolve_purge
#print axioms predicate_truth
#print axioms predicate_clean
