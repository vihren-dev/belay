module

public import Belay.Sqlite.Model.Values.Core.Comparison
public import Belay.Sqlite.Model.Values.Core.Functions
public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.Core.Profile
import all Belay.Sqlite.Model.Values.Core.Comparison
import all Belay.Sqlite.Model.Values.Core.Functions
import all Belay.Sqlite.Model.Values.Core.Names
import all Belay.Sqlite.Model.Values.Core.Profile

public section

set_option doc.verso true

/-! Facts about the BINARY ordering used to prove properties of SQL collations. -/

namespace Belay.Sqlite.Model

/-- For every value of nonzero rank ({name}`Value.rank`), NULL comes before it in
{name}`Value.compare`. Rank 0 holds NULL and also a NaN REAL, which the model never makes and
which compares equal to NULL. Proof sketch: NULL has rank 0, and a nonzero rank is positive, so
the first comparison of {name}`Value.compare`, by rank, gives {lean}`Ordering.lt`. -/
theorem Value.compare_null (value : Value) (ranked : value.rank ≠ 0) : Value.compare .null value = .lt := by
  have before : Ord.compare (0 : Nat) value.rank = .lt := Nat.compare_eq_lt.mpr (Nat.pos_of_ne_zero ranked)
  have null : Value.rank .null = 0 := rfl
  simp only [Value.compare, compareLex, compareOn, null, before, Ordering.then]

/-- If two values compare equal, they are identical or neither is text.
Proof sketch: equal comparison implies equal ranks and bytes. Only text has rank two,
and its bytes determine the value. -/
theorem Value.compare_eq_text {first second : Value} (equal : Value.compare first second = .eq) :
    first = second ∨ (∀ bytes, first ≠ .text bytes ∧ second ≠ .text bytes) := by
  have parts := equal
  simp only [Value.compare, compareLex_eq_eq, compareOn] at parts
  have ranks : first.rank = second.rank := Std.LawfulEqCmp.eq_of_compare parts.1
  have bytes : first.bytes = second.bytes := Std.LawfulEqCmp.eq_of_compare parts.2.2
  cases first <;> cases second <;> simp_all [Value.rank, Value.bytes]
  all_goals
    have impossible := parts.1
    split at impossible <;> contradiction

/-- For every positive integer, multiplying two integers by it keeps their order. Proof sketch: the three cases of
the order of the integers; a product with a positive number keeps a strict order and an equality. -/
theorem Int.compare_mul_positive (first second scale : Int) (positive : 0 < scale) :
    Ord.compare (first * scale) (second * scale) = Ord.compare first second := by
  rcases Int.lt_trichotomy first second with less | equal | greater
  · rw [Int.compare_eq_lt.2 less, Int.compare_eq_lt.2 (Int.mul_lt_mul_of_pos_right less positive)]
  · rw [equal, Int.compare_eq_eq.2 rfl, Int.compare_eq_eq.2 rfl]
  · rw [Int.compare_eq_gt.2 greater, Int.compare_eq_gt.2 (Int.mul_lt_mul_of_pos_right greater positive)]

/-- For every pair of integer values, the SQLite comparison agrees with integer order.
Proof sketch: the ranks agree and the scale is positive, so {name}`Int.compare_mul_positive`
reduces the scaled comparison to the original one. -/
theorem Value.compare_integer (first second : Int) :
    Value.compare (.integer first) (.integer second) = Ord.compare first second := by
  have positive : (0 : Int) < 2 ^ 1074 := Int.pow_pos (by decide)
  simp only [Value.compare, compareLex, compareOn, Value.rank, Value.scaled, Value.bytes,
    Int.compare_mul_positive _ _ _ positive]
  cases Ord.compare first second <;> rfl

/-- Every text value has rank two. Proof sketch: compute its rank. -/
theorem Value.rank_text (bytes : List UInt8) : (Value.text bytes).rank = 2 := by rfl

/-- Two values with different ranks cannot compare equal. Proof sketch:
the first comparison in {name}`Value.compare` orders the ranks. -/
theorem Value.compare_ne_of_rank_ne {x y : Value} (h : x.rank ≠ y.rank) :
    x.compare y ≠ .eq := by
  intro eq
  simp only [Value.compare, compareLex, compareOn, Ordering.then_eq_eq] at eq
  exact h (Nat.compare_eq_eq.mp eq.1)

/-- Every integer sorts before every text value. Proof sketch: their ranks
are one and two, so the first comparison decides the order. -/
theorem Value.compare_integer_text (n : Int) (bytes : List UInt8) :
    Value.compare (.integer n) (.text bytes) = .lt := by
  simp only [Value.compare, compareLex, compareOn, Value.rank, Ordering.then]
  rfl

/-- Every SQL text value follows every integer in the storage class order.
Proof sketch: text has rank two and integers have rank one. -/
theorem Value.compare_text_integer (bytes : List UInt8) (n : Int) :
    Value.compare (.text bytes) (.integer n) = .gt := by
  simp only [Value.compare, compareLex, compareOn, Value.rank, Ordering.then]
  rfl

/-- Every blob follows every integer in the storage class order.
Proof sketch: blobs have rank three and integers have rank one. -/
theorem Value.compare_blob_integer (bytes : List UInt8) (n : Int) :
    Value.compare (.blob bytes) (.integer n) = .gt := by
  simp only [Value.compare, compareLex, compareOn, Value.rank, Ordering.then]
  rfl

/-- Blobs and integers have distinct ranks. Proof sketch: compare three with one. -/
theorem Value.rank_blob_ne_integer (bytes : List UInt8) (number : Int) :
    (Value.blob bytes).rank ≠ (Value.integer number).rank := by simp [Value.rank]

/-- Blobs and REALs have distinct ranks. Proof sketch: a REAL has rank zero or one,
and a blob has rank three. -/
theorem Value.rank_blob_ne_real (bytes : List UInt8) (bits : UInt64) :
    (Value.blob bytes).rank ≠ (Value.real bits).rank := by
  simp only [Value.rank]
  split <;> omega

/-! Laws for connection counter reads and updates. -/

/-- For every counters, applying the counts of a statement that leaves the counters gives the
same counters. Proof sketch: the definitions. -/
@[simp] theorem Counters.apply_default (counters : Counters) : counters.apply {} = counters := by
  simp [Counters.apply, Option.or]

/-- For every counters, the view for a statement that reads no counter knows none of them. Proof
sketch: no kind is in the empty list, so each field is none. -/
@[simp] theorem Counters.view_nil (counters : Counters) : counters.view [] = {} := by
  simp [Counters.view]

/-- For every counters, no counter is unknown for a statement that reads none. Proof sketch: the
empty list has no first element. -/
@[simp] theorem Counters.firstUnknown_nil (counters : Counters) : counters.firstUnknown [] = none := by
  rfl

/-- For every counters and list of kinds, if the first counters know every kind of the list, each
of those kinds has a value in the first counters. Proof sketch: a kind without a value would be
found by {name}`Counters.firstUnknown`. -/
theorem Counters.read_ne_none_of_firstUnknown {counters : Counters} {reads : List CounterKind}
    (known : counters.firstUnknown reads = none) {kind : CounterKind} (member : kind ∈ reads) :
    counters.read kind ≠ none := by
  intro absent
  have := List.find?_eq_none.mp known kind member
  simp [absent] at this

/-- For every pair of counters where the first know at most what the second know, and every kind
that the first counters know, the second counters have the same value for the kind. Proof sketch:
split on the kind; the known value of the first rules out the case that it is unknown. -/
theorem Counters.LessKnown.read_eq {first second : Counters} (less : first.LessKnown second)
    {kind : CounterKind} (known : first.read kind ≠ none) : second.read kind = first.read kind := by
  obtain ⟨changes, total, last⟩ := less
  cases kind <;> simp only [Counters.read] at known ⊢
  · rcases changes with unknown | same
    · simp [unknown] at known
    · rw [same]
  · rcases total with unknown | same
    · simp [unknown] at known
    · rw [same]
  · rcases last with unknown | same
    · exact absurd unknown known
    · exact same.symm

/-- For every pair of counters where the first know at most what the second know, and every list
of kinds that the first counters know: the views for the list ({name}`Counters.view`) are the
same, and the second counters know the list too. Proof sketch: a kind of the list has a value in
the first counters, so the second counters have the same value ({name}`Counters.LessKnown.read_eq`);
a kind outside the list is unknown in both views. -/
theorem Counters.LessKnown.view_eq {first second : Counters} (less : first.LessKnown second)
    {reads : List CounterKind} (known : first.firstUnknown reads = none) :
    first.view reads = second.view reads ∧ second.firstUnknown reads = none := by
  have same : ∀ kind ∈ reads, second.read kind = first.read kind := fun kind member =>
    less.read_eq (Counters.read_ne_none_of_firstUnknown known member)
  refine ⟨?_, ?_⟩
  · have changes : CounterKind.changes ∈ reads → first.changes = second.changes := fun member => by
      have := same _ member
      exact Option.map_injective (fun _ _ => Int.ofNat.inj) this.symm
    have total : CounterKind.totalChanges ∈ reads → first.totalChanges = second.totalChanges := fun member => by
      have := same _ member
      exact Option.map_injective (fun _ _ => Int.ofNat.inj) this.symm
    have last : CounterKind.lastInsertRowid ∈ reads → first.lastInsertRowid = second.lastInsertRowid := fun member => by
      have := same _ member
      exact this.symm
    simp only [Counters.view, Counters.mk.injEq, List.contains_iff_mem]
    exact ⟨by by_cases member : CounterKind.changes ∈ reads <;> simp [member, changes],
      by by_cases member : CounterKind.totalChanges ∈ reads <;> simp [member, total],
      by by_cases member : CounterKind.lastInsertRowid ∈ reads <;> simp [member, last]⟩
  · apply List.find?_eq_none.mpr
    intro kind member unknown
    have := same kind member
    have firstKnown := Counters.read_ne_none_of_firstUnknown known member
    simp only [decide_eq_true_eq] at unknown
    rw [unknown] at this
    exact firstKnown this.symm

/-- For every pair of counters where the first know at most what the second know, and every
counts: the first counters after the counts know at most what the second counters after the counts
know. Proof sketch: a value that the counts set is the same on both sides; otherwise the value of
the first counters is unknown or the same as the second, and the total adds the same number. -/
theorem Counters.LessKnown.apply {first second : Counters} (less : first.LessKnown second) (counts : Counts) :
    (first.apply counts).LessKnown (second.apply counts) := by
  obtain ⟨changes, total, last⟩ := less
  refine ⟨?_, ?_, ?_⟩
  · rcases h : counts.changes with _ | value
    · simpa [Counters.apply, h] using changes
    · simp [Counters.apply, h]
  · rcases total with h | h <;> simp [Counters.apply, h]
  · rcases h : counts.lastRowid with _ | value
    · simpa [Counters.apply, h] using last
    · simp [Counters.apply, h]

/-- A known change count is sufficient for a singleton changes read.
Proof sketch: compute the one lookup and substitute its result. -/
theorem Counters.firstUnknown_changes {c : Counters} {n : Nat} (known : c.changes = some n) :
    c.firstUnknown [.changes] = none := by simp [Counters.firstUnknown, Counters.read, known]

/-! Laws for identifier equality. -/

/-- For every identifier, {name}`Identifier.sameName` returns true when both arguments are that
identifier. Proof sketch: the folded byte list equals itself. -/
@[simp] theorem Identifier.sameName_self (name : Identifier) : name.sameName name = true := by
  simp [Identifier.sameName]

/-- For any two identifiers, {name}`Identifier.sameName` compares their ASCII-folded bytes.
Proof sketch: this is the defining comparison. -/
theorem Identifier.sameName_eq (left right : Identifier) :
    left.sameName right = (left.folded == right.folded) := by rfl

/-- For every name that is the keyword {lit}`pragma_table_info` without ASCII case, the lowercase name starts with
{lit}`pragma_`, which is the test of {lit}`resolveReference` for a table-valued pragma. Proof sketch: the lowercase
name is the keyword ({name}`equalsKeyword`), which starts with {lit}`pragma_` by computation. -/
theorem Identifier.pragma_prefix_of_isKeyword (name : Identifier)
    (isFunction : name.isKeyword (bytes! "pragma_table_info") = true) :
    (bytes! "pragma_").isPrefixOf name.folded = true := by
  have folded : name.folded = bytes! "pragma_table_info" := by
    simpa [Identifier.isKeyword, equalsKeyword, Identifier.folded] using isFunction
  rw [folded]
  decide

/-- Comparison with an identifier built from text folds the ASCII bytes of both names.
Proof sketch: expand UTF-8 conversion and the fold used by identifier equality. -/
theorem Identifier.sameName_ofString (text : String) (name : Identifier) :
    (Identifier.ofString text).sameName name =
      (let fold := fun byte : UInt8 => if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte
       text.toUTF8.toList.map fold == name.bytes.map fold) := by rfl

/-- For every two names: the names are the same in one order exactly when they are the same in the other. Proof
sketch: the comparison is equality of the folded names, which is symmetric. -/
theorem Identifier.sameName_comm (left right : Identifier) : left.sameName right = right.sameName left := by
  unfold Identifier.sameName
  by_cases same : left.folded = right.folded
  · simp [same]
  · have different : ¬ right.folded = left.folded := fun h => same h.symm
    rw [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr different]

/-- Each of the four schema table names has the reserved prefix.
Matching a name ignores ASCII case, as does the prefix test.
Proof sketch: Reduce each schema spelling to its folded prefix test. -/
theorem reservedName_of_schema_name {name : Identifier}
    (same : name.sameName (name! "sqlite_master") = true ∨ name.sameName (name! "sqlite_schema") = true ∨
      name.sameName (name! "sqlite_temp_master") = true ∨ name.sameName (name! "sqlite_temp_schema") = true) :
    reservedName name = true := by
  have prefixed : ∀ other : Identifier, name.sameName other = true →
      (bytes! "sqlite_").isPrefixOf other.folded = true → reservedName name = true := by
    intro other same pre
    simp only [Identifier.sameName, beq_iff_eq] at same
    simp only [reservedName, same, pre]
  rcases same with h | h | h | h <;> exact prefixed _ h (by decide)

/-- Names with identical folded bytes have the same reserved prefix test.
Proof sketch: Rewrite the folded bytes in the prefix test. -/
theorem reservedName_of_folded {left right : Identifier} (same : left.folded = right.folded) :
    reservedName left = reservedName right := by
  simp only [reservedName, same]

end Belay.Sqlite.Model

/-! Equality of values in the result row order. -/

namespace Belay.Sqlite.Model.Resolved

/-- For each pair of values, {name}`compareNormal` returns equality if and only if the two
values are identical. Proof sketch: apply the lawful equality comparison for this order. -/
theorem compareNormal_eq_iff (first second : Value) : compareNormal first second = .eq ↔ first = second :=
  Std.LawfulEqCmp.compare_eq_iff_eq

/-! The scalar evaluator uses this classification to discharge the cases that can fail. -/

/-- A function can fail on its own exactly in the six cases below.
Proof sketch: inspect each constructor of the function name. -/
theorem ScalarFunction.canFail_iff (function : ScalarFunction) :
    function.canFail = true ↔ function = .abs ∨ function = .zeroblob ∨ function = .like ∨
      function = .glob ∨ function = .unistr ∨ function = .printf := by
  cases function <;> simp [ScalarFunction.canFail]

end Belay.Sqlite.Model.Resolved
