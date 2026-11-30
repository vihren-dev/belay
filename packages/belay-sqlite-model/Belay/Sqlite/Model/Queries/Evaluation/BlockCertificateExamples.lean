import Belay.Sqlite.Model.Queries.Evaluation.BlockCertificateValid
import Belay.Sqlite.Model.Queries.Evaluation.QueryRun

set_option doc.verso true

/-! Checked examples of the certificate of one query block
({name}`Belay.Sqlite.Model.Resolved.BlockCertificate`). Each example checks the list evaluator
with a certificate ({lit}`Query.results`, {lit}`Query.fails`, {lit}`Query.run`) and the check of
a certificate ({lit}`BlockCertificate.valid`): the default certificate gives the sample, a valid
certificate gives another result that SQL permits, and an invalid certificate is rejected. -/

namespace Belay.Sqlite.Model.Resolved.BlockCertificateExamples

open Belay.Sqlite.Model

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- A query without {lit}`FROM` sources, {lit}`WHERE` and {lit}`ORDER BY`, over the given source
rows: an aggregate query when {lit}`aggregate` is true. -/
def block (columns : List Output) (aggregate : Bool) (distinct : Option (List Collation) := none)
    (limit : Option Nat := none) : Query :=
  { sources := [], filter := none, aggregate, groupBy := [], columns,
    names := columns.map fun _ => "c", orderBy := [], offset := 0, limit, distinct }

/-- The rows {lit}`'a'` and {lit}`'b'`. -/
def lettersAB : List (List Value) := [[text "a"], [text "b"]]

/-- {lit}`SELECT group_concat(c0)` over {name}`lettersAB`. -/
def concat : Query := block [.aggregate (.groupConcat (.column 0) none)] true

/-- The certificate that makes the {lit}`group_concat` column read {lit}`'b'` first. -/
def concatReversed : BlockCertificate :=
  { groups := [(lettersAB, { columns := [(0, { rows := some [[text "b"], [text "a"]] })] })] }

-- `group_concat` reads the rows of its group in the arrangement of the certificate.
example : concat.results context lettersAB = [[text "a,b"]] := by decide +kernel
example : concat.results context lettersAB concatReversed = [[text "b,a"]] := by decide +kernel
example : concatReversed.Valid context concat lettersAB := by decide +kernel
-- An arrangement that is not a permutation of the group is not valid.
example : ¬ BlockCertificate.Valid context concat lettersAB
    { groups := [(lettersAB, { columns := [(0, { rows := some [[text "b"]] })] })] } := by
  decide +kernel
-- A key that is not a group of the run is not valid.
example : ¬ BlockCertificate.Valid context concat lettersAB { groups := [([[text "c"]], {})] } := by
  decide +kernel

/-- The rows {lit}`'a'` and {lit}`'A'`, equal under {lit}`NOCASE`. -/
def lettersCase : List (List Value) := [[text "a"], [text "A"]]

/-- {lit}`SELECT min(c0 COLLATE NOCASE)` over {name}`lettersCase`. -/
def least : Query := block [.aggregate (.min (.column 0) .nocase)] true

-- `min` over a tie gives the member of the certificate; a value outside the class is not valid.
example : least.results context lettersCase = [[text "a"]] := by decide +kernel
example : least.results context lettersCase
    { groups := [(lettersCase, { columns := [(0, { member := some (text "A") })] })] } =
    [[text "A"]] := by decide +kernel
example : BlockCertificate.Valid context least lettersCase
    { groups := [(lettersCase, { columns := [(0, { member := some (text "A") })] })] } := by
  decide +kernel
example : ¬ BlockCertificate.Valid context least lettersCase
    { groups := [(lettersCase, { columns := [(0, { member := some (text "b") })] })] } := by
  decide +kernel

/-- Two rows with an id and a name. -/
def named : List (List Value) := [[.integer 1, text "x"], [.integer 2, text "y"]]

/-- {lit}`SELECT c1, count(*)` over {name}`named`: a bare column of the one group. -/
def bare : Query := block [.scalar (.column 1), .aggregate .countRows] true

-- The bare column reads the row of the group that the certificate gives.
example : bare.results context named = [[text "x", .integer 2]] := by decide +kernel
example : bare.results context named
    { groups := [(named, { columnRows := [(0, [.integer 2, text "y"])] })] } =
    [[text "y", .integer 2]] := by decide +kernel
example : BlockCertificate.Valid context bare named
    { groups := [(named, { columnRows := [(0, [.integer 2, text "y"])] })] } := by
  decide +kernel
example : ¬ BlockCertificate.Valid context bare named
    { groups := [(named, { columnRows := [(0, [.integer 3, text "z"])] })] } := by
  decide +kernel

/-- {lit}`SELECT DISTINCT c0` under {lit}`NOCASE` over {name}`lettersCase`. -/
def distinctCase : Query := block [.scalar (.column 0)] false (distinct := some [.nocase])

-- DISTINCT keeps the first member of each class in the arrangement of the certificate.
example : distinctCase.results context lettersCase = [[text "a"]] := by decide +kernel
example : distinctCase.results context lettersCase
    { distinct := some [([text "A"], []), ([text "a"], [])] } = [[text "A"]] := by decide +kernel
example : BlockCertificate.Valid context distinctCase lettersCase
    { distinct := some [([text "A"], []), ([text "a"], [])] } := by decide +kernel
example : ¬ BlockCertificate.Valid context distinctCase lettersCase
    { distinct := some [([text "A"], [])] } := by decide +kernel

/-- {lit}`SELECT c0 LIMIT 1` over {name}`lettersAB`: the cut is inside the one tie group. -/
def firstOne : Query := block [.scalar (.column 0)] false (limit := some 1)

-- LIMIT takes its row from the tie group in the arrangement of the certificate.
example : firstOne.results context lettersAB = [[text "a"]] := by decide +kernel
example : firstOne.results context lettersAB { ties := [[([text "b"], []), ([text "a"], [])]] } =
    [[text "b"]] := by decide +kernel
example : BlockCertificate.Valid context firstOne lettersAB
    { ties := [[([text "b"], []), ([text "a"], [])]] } := by decide +kernel

/-- The integers {lit}`MAX_INT`, {lit}`-1` and {lit}`1`, in scan order. -/
def nearMax : List (List Value) := [[.integer 9223372036854775807], [.integer (-1)], [.integer 1]]

/-- {lit}`SELECT sum(c0)` over {name}`nearMax`. -/
def total : Query := block [.aggregate (.sum (.column 0))] true

/-- The certificate that makes {lit}`sum` add {lit}`1` before {lit}`-1`. -/
def overflowOrder : BlockCertificate :=
  let arranged : List (List Value) :=
    [[.integer 9223372036854775807], [.integer 1], [.integer (-1)]]
  { groups := [(nearMax, { columns := [(0, { rows := some arranged })] })] }

-- `sum` over MAX_INT, 1, -1 overflows in one arrangement and not in the scan order.
example : total.fails context nearMax = false := by decide +kernel
example : total.fails context nearMax overflowOrder = true := by decide +kernel
example : overflowOrder.Valid context total nearMax := by decide +kernel
example : (total.run context nearMax overflowOrder).overflow = true := by decide +kernel
example : (total.run context nearMax).rows = [[.integer 9223372036854775807]] := by decide +kernel

-- The default certificate is valid for each query of the examples.
example : ({} : BlockCertificate).Valid context total nearMax := BlockCertificate.valid_default ..

end Belay.Sqlite.Model.Resolved.BlockCertificateExamples
