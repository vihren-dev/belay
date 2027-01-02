import Belay
import BelaySqlite.Exec
import SqliteMigration.Interaction

set_option doc.verso true

/-! Run actual statements through the sampler and replayable read engine.
The p5/reads harness suite checks the native labels, values, order and errors.
A single native order can be a different legal choice than the first sample. -/

namespace ReadComparison
open Belay.Sqlite Belay.Sqlite.Model BelayFoundations.Exec

/-- Two peers, duplicate cells, two unmatched outer rows and an order-sensitive sum. -/
private def seed : Belay.Sqlite.Database := db! r"
  CREATE TABLE t(id INTEGER,k INTEGER,v INTEGER);
  INSERT INTO t VALUES(10,1,7),(20,1,7),(30,2,NULL);
  CREATE TABLE u(k INTEGER,z INTEGER);
  INSERT INTO u VALUES(1,8),(1,9),(3,6);
  CREATE VIEW visible AS SELECT id,k FROM t WHERE v IS NOT NULL;
  CREATE TABLE risk(n INTEGER);
  INSERT INTO risk VALUES(9223372036854775807),(1),(-1);"

-- The missing name fails preparation before LIMIT zero can skip any rows.
set_option sql.orderWarnings false in
/-- M06 projection, bindings, duplicate matches, padding and a missing name even at LIMIT zero. -/
private def joins : List (String × Script) := [
  ("bind", sql r"SELECT ?1 AS x, ?1 + ?2 AS y, NULL AS missing" 6 8),
  ("filter", sql r"SELECT v AS repeated FROM t WHERE k=?1 ORDER BY id" 1),
  ("inner", sql r"SELECT id,z FROM t JOIN u ON t.k=u.k ORDER BY id,z"),
  ("left", sql r"SELECT * FROM t LEFT JOIN u USING(k) ORDER BY id,z"),
  ("full", sql r"SELECT k,id,z FROM t FULL JOIN u USING(k) ORDER BY k,id,z"),
  ("where", sql r"SELECT id FROM t LEFT JOIN u ON t.k=u.k WHERE z IS NULL ORDER BY id"),
  ("missing", sql r"SELECT missing FROM t LIMIT 0")]

-- The invalid limit is a runtime fault on every order.
set_option sql.orderWarnings false in
/-- M07 groups, DISTINCT, pagination, cut ties and compound labels. -/
private def groups : List (String × Script) := [
  ("group", sql r"SELECT k AS g,count(*) AS n,sum(v) AS s FROM t GROUP BY k HAVING count(*)>1 ORDER BY k"),
  ("bare", sql r"SELECT k AS g,id AS who,sum(v) AS s FROM t GROUP BY k ORDER BY k"),
  ("distinct", sql r"SELECT DISTINCT k AS g FROM t ORDER BY g DESC"),
  ("empty", sql r"SELECT count(*) AS n,sum(v) AS s FROM t WHERE id=0"),
  ("cut", sql r"SELECT id AS who FROM t ORDER BY k LIMIT 1 OFFSET 1"),
  ("ranked", sql r"SELECT id FROM t ORDER BY k"),
  ("page", sql r"SELECT id FROM t ORDER BY id DESC LIMIT ?1 OFFSET ?2" 2 1),
  ("limit-type", sql r"SELECT id FROM t LIMIT ?1" "bad"),
  ("compound", sql r"SELECT k AS key FROM t UNION ALL SELECT k FROM u ORDER BY key"),
  ("union", sql r"SELECT k AS key FROM t UNION SELECT k FROM u ORDER BY key DESC")]

/-- M08 nested reads, correlation, derived sources, CTEs and a stored view. -/
private def nested : List (String × Script) := [
  ("nested", sql r"SELECT (SELECT id FROM t WHERE k=1) AS chosen"),
  ("correlated", sql r"SELECT id,(SELECT z FROM u WHERE u.k=t.k ORDER BY z LIMIT 1) AS z FROM t ORDER BY id"),
  ("exists", sql r"SELECT id FROM t WHERE EXISTS(SELECT 1 FROM u WHERE u.k=t.k) ORDER BY id"),
  ("derived", sql r"SELECT d.k FROM (SELECT k FROM t WHERE v IS NOT NULL) AS d ORDER BY d.k"),
  ("cte", sql r"WITH c AS (SELECT id FROM t WHERE k=1) SELECT id FROM c ORDER BY id DESC"),
  ("view", sql r"SELECT id,k FROM visible ORDER BY id")]

/-- M09 conversion, collation, time, arithmetic, order-sensitive failure and an unknown counter. -/
private def scalar : List (String × Script) := [
  ("cast", sql r"SELECT CAST('0042' AS INTEGER) AS n,'A'='a' COLLATE NOCASE AS eq,hex(x'0102') AS bytes"),
  ("calendar", sql r"SELECT date('2024-02-29','+1 day') AS d"),
  ("lazy", sql r"SELECT CASE WHEN ?1 THEN 9 ELSE abs(-9223372036854775808) END AS x" 1),
  ("overflow", sql r"SELECT abs(-9223372036854775808) AS x"),
  ("order-fault", sql r"SELECT sum(n) AS risk FROM risk"),
  ("counter", sql r"SELECT changes() AS n")]

/-- M10 subtype propagation, JSON5, JSONB, table rows, aggregation and a reached fault. -/
private def json : List (String × Script) := [
  ("json", sql r"SELECT json_extract('[1,2]', '$[1]') AS n,json_array(json('[1]')) AS sub"),
  ("json5", sql r"SELECT json_extract('{a:5}', '$.a') AS n"),
  ("jsonb", sql r"SELECT jsonb_extract(jsonb('[4,5]'), '$[0]') AS n"),
  ("json-each", sql r"SELECT key,value FROM json_each('[8,8,9]') ORDER BY key"),
  ("json-group", sql r"SELECT json_group_array(v) AS xs FROM t WHERE k=1"),
  ("malformed", sql r"SELECT json_extract('bad', '$.x') AS x")]

set_option sql.orderWarnings false in
/-- Additional grouped, nested, derived and compound witnesses. -/
private def choices : List (String × Script) := [
  ("group-order", sql r"SELECT k AS g,group_concat(id) AS ordered_ids FROM t GROUP BY k ORDER BY k"),
  ("group-cut", sql r"SELECT id AS bucket,count(*) AS n FROM t GROUP BY id ORDER BY n LIMIT 1"),
  ("nested-tie", sql r"SELECT (SELECT v FROM (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) ORDER BY k LIMIT 1) AS chosen"),
  ("derived-cut", sql r"SELECT d.id FROM (SELECT id FROM t ORDER BY k LIMIT 1) AS d"),
  ("compound-cut", sql r"SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1 ORDER BY k LIMIT 1"),
  ("group-permute", sql r"SELECT 3-k AS g,group_concat(id) AS ids FROM t GROUP BY k"),
  ("operand-risk", sql r"SELECT sum(n) AS risk FROM risk UNION ALL SELECT 0"),
  ("operand-skip", sql r"SELECT 0 UNION ALL SELECT sum(n) FROM risk LIMIT 1")]

/-- The reference sampler stops on these inputs. The counter case deliberately
withholds the value of changes(). Native SQLite knows its own counter. -/
private def gaps := ["bare", "nested", "lazy", "order-fault", "counter", "operand-risk"]

/-- The tests use exact storage classes. Text is serialized as UTF-8 bytes. -/
private def render : Value → String
  | .null => "null"
  | .integer n => s!"i{n}"
  | .text bs => "t" ++ String.intercalate "." (bs.map toString)
  | .real _ => "unexpected REAL"
  | .blob _ => "unexpected BLOB"

/-- Render a supported observation and distinguish the phase of a SQL error.
Labels come from the handle that actually ran. -/
private def fields (result : BelaySqlite.Result) : Except String String := do
  match result.origin, result.reply with
  | .prepareError .., .error code => return s!"prepare:{code}\t\t"
  | .executed p (some _), .error code =>
    return s!"step:{code}\t" ++ String.intercalate "|" p.bound.resultNames ++ "\t"
  | .executed p none, .rows rows =>
    let cells := rows.map fun row => String.intercalate "," (row.map render)
    return "rows\t" ++ String.intercalate "|" p.bound.resultNames ++ "\t" ++ String.intercalate ";" cells
  | .prepareError .., .rows _ | .prepareError .., .done _ | .executed .., .done _
  | .executed _ (some _), .rows _ | .executed _ none, .error _ => throw "unexpected reply or error phase"

/-- Reconstruct each path from its receipt, including support gaps.
An executed read always preserves the connection and advances time once. -/
private def observe (req : Interaction.Request) (s : BelaySqlite.Session)
    (hidden : World BelaySqlite.Public) : Except String (Option BelaySqlite.Result) := do
  let receipt := BelaySqlite.capture .pinned (SqliteMigration.request req) s
    BelaySqlite.Read.evaluate (fun _ => 0) hidden
  let some ending := receipt.check | throw "replay receipt rejected"
  match ending with
  | .gap _ => return none
  | .value (result, t) =>
    unless s.connection == t.connection && t.index == s.index + 1 && t.clock.isNone do
      throw "read changed state or failed to advance"
    return some result

/-- At ranked or listed results, check both membership of each concrete
replay and a witness for each listed rank. Predicate-backed outputs
have no such finite list. Their joint replies are checked by the fixture. -/
private def checkRanks (key : String) (s : Interaction.State) (req : Interaction.Request)
    (replies : List BelaySqlite.Reply) : Except String Unit := do
  let out ← match runScriptStep ⟨.pinned, .execution⟩ s.clock s.index s.connection req.statement req.values with
    | .continued out _ [] => pure out
    | .continued _ _ (_ :: _) | .ended _ => throw "expected a single continuing read"
  let ranks ← match out with
    | .rows rank => pure [rank]
    | .oneOf rs => pure rs
    | .permitted _ =>
      unless ["group-order", "group-permute", "derived-cut"].contains key do throw "unexpected predicate result"
      return ()
    | .done _ | .error _ | .unmodeled _ => throw "expected ranked replies"
  let permits := fun rank (reply : BelaySqlite.Reply) => match reply with
    | .rows rows => Bags.Ranked.permits rank rows
    | .done _ | .error _ => false
  unless replies.all (fun r => ranks.any (permits · r)) &&
      ranks.all (fun rank => replies.any (permits rank)) do
    throw "replays differ from listed ranks"

/-- For group-permute, vary the first aggregate's input independently of
the final tie. For three tied rows also move only the first behind the second. -/
private def schedules (key : String) : List (World BelaySqlite.Public) :=
  if key == "group-permute" then
    [fun d => Fin.last d.last, fun d => if d.site == 0 then 0 else Fin.last d.last,
     fun d => if d.site == 0 then Fin.last d.last else 0]
  else [fun d => Fin.last d.last, fun d => d.decode 1, fun d => if d.last > 1 then d.decode 1 else 0]

/-- The canonical run must agree with the reference, including its
successor. Require support gaps on the designated negative controls only. -/
private def check (key : String) (script : Script) : Except String (List String) := do
  let [(stmt, bindings)] := script.statements | throw "expected one request"
  let req : Interaction.Request := ⟨stmt, bindings⟩
  let original : Interaction.State := ⟨none, 0, {
    state := { database := seed.raw, counters := if key == "counter" then {} else .newConnection }
    foreignKeys := Profile.pinned.foreignKeys, recursiveTriggers := Profile.pinned.recursiveTriggers }⟩
  let s := SqliteMigration.view original
  let first ← observe req s (fun _ => 0)
  match (Interaction.sample ⟨.pinned, .execution⟩ original req).outcome, first with
  | .unsupported _, none =>
    unless gaps.contains key do throw "unexpected support gap"
    return ["gap"]
  | .ret r t, some sample =>
    let old := SqliteMigration.view t
    unless !gaps.contains key && SqliteMigration.reply r == sample.reply &&
        old.connection == s.connection && old.index == 1 && old.clock.isNone do
      throw "reference and first replay disagree"
    let mut witnesses := [sample]
    for schedule in schedules key do
      let some result ← observe req s schedule | throw "alternate schedule stopped"
      witnesses := witnesses ++ [result]
    let replies := (witnesses.map (·.reply)).eraseDups
    if replies.length > 1 then checkRanks key original req replies
    return (← witnesses.mapM fields).eraseDups
  | .unsupported _, some _ | .ret .., none => throw "reference and replay disagree on support"
  | .diverged, _ => throw "reference diverged"

/-- Print each distinct response actually reached, without claiming completeness. -/
private def run : IO Unit := do
  for (key, script) in joins ++ groups ++ nested ++ scalar ++ json ++ choices do
    match check key script with
    | .error msg => throw (IO.userError s!"{key} {msg}")
    | .ok observations => for entry in observations do IO.println s!"{key}\t{entry}"

#eval run

end ReadComparison
