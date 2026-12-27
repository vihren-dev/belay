module

public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec

public section

set_option doc.verso true

/-! Local dependencies for a write whose only effect on rows is at its
target. The dispatcher supplies the physical images. -/

namespace Belay.Sqlite.Model.Resolved

/-- Return the local target position and the reads of every nested query
that can occur in assignments, filters or RETURNING. The target's own
layout is always required in addition to these reads. For example, an
UPDATE with a scalar subquery reads the source even when it ultimately
matches no rows. Leave indirect writes to a separate analysis. -/
@[expose] def Statement.plainWrite : Statement → Option (Nat × List QueryRead)
  | .update pos _ _ _ subs none | .delete pos _ _ subs none =>
    some (pos, subs.flatMap fun q => q.dependencies [])
  | .update .. | .delete .. | .insert .. | .upsert .. | .insertSelect ..
  | .begin | .rollback | .commit | .setting .. | .createTable .. | .createView ..
  | .createTrigger .. | .createIndex .. | .addColumn .. | .drop .. | .rewrite ..
  | .dropColumn .. | .createTableAs .. | .prepareError .. | .query .. => none

/-- To check whether trigger execution stays in one schema, collect
every query in the step, including discarded SELECTs that may fail. -/
@[expose] def Step.readQueries : Step → List Query
  | .insert _ _ _ _ subs _ | .update _ _ _ subs _ | .delete _ _ subs _ => subs
  | .query q subs => q :: subs
  | .raise .. => []

/-- A query local to the focused catalog can read only current tables
of that catalog. Position numbers at or above its length may refer to
appended schemas. Reject pragmas and initial images. -/
def Query.localTables (q : Query) (catalog : Catalog) : Bool :=
  (q.dependencies []).all fun
    | .current pos => (catalog.tableAt pos).isSome
    | .initial _ | .pragma _ => false

/-- Check the closure of a write before carrying an unrelated schema.
The resolved programs include every possibly fired trigger. Reuse
{name}`writtenTables` to visit their writes, replacement deletes and
cascading key actions with the resolver's visited set. Foreign key
lookups and index checks stay in the target schema. Reject exhausted
fuel, cross-schema writes and nonlocal scans. A TEMP trigger can fire
on MAIN, so its body must pass the same checks as a persistent trigger.
This check concerns isolation between schemas only. -/
def WriteRules.staysLocal (rules : WriteRules) (catalogs : Schemas Catalog)
    (slot : SchemaId) (stmt : Statement) (queries : List Query) : Bool := Id.run do
  let some catalog := catalogs.get slot | return false
  let some root := stmt.fireRequest rules.keys | return false
  let initial := [{ root with slot }]
  let env := ReadEnvironment.forWrite catalogs slot
  let some targets := writtenTables catalog rules.keys rules.recursive rules.programs env
      (triggerFuel catalog env) initial initial | return false
  return rules.slot == slot && targets.all (fun ref => ref.schema == slot) &&
    queries.all (·.localTables catalog) && rules.programs.all fun prog =>
      prog.targetSchema == slot && prog.body.all fun step =>
        (step.request none).all (·.slot == slot) &&
        step.readQueries.all (·.localTables catalog)

/-- Guard the existing schema isolation test when the plan has indirect
row effects. With no attached rules this extra check imposes no conditions.
A passing result alone does not establish that the write is independent
of a particular layout. -/
def Statement.indirectLocal (stmt : Statement) (catalogs : Schemas Catalog)
    (slot : SchemaId) : Bool :=
  match stmt with
  | .insert _ _ _ subs (some rules) | .upsert _ _ _ _ _ subs (some rules)
  | .update _ _ _ _ subs (some rules) | .delete _ _ _ subs (some rules) =>
    rules.staysLocal catalogs slot stmt subs
  | .insertSelect _ _ q _ _ _ subs (some rules) =>
    rules.staysLocal catalogs slot stmt (q :: subs)
  | .drop _ (some rules) => rules.staysLocal catalogs slot stmt []
  | .insert .. | .upsert .. | .update .. | .delete .. | .insertSelect .. | .drop ..
  | .begin | .rollback | .commit | .setting .. | .createTable .. | .createView ..
  | .createTrigger .. | .createIndex .. | .addColumn .. | .rewrite ..
  | .dropColumn .. | .createTableAs .. | .prepareError .. | .query .. => true

end Belay.Sqlite.Model.Resolved
