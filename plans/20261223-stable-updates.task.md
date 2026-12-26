# Updates with stable subqueries

DONE.

SQLite 3.51.0 update-11.1 and update-11.2 read an unchanged column
of the updated table through IN. The model must accept these statements
and return the expected rows. A read of a changing column, a change to row
identity, an indirect write or an order-sensitive read must still fail
closed. Keep the restrictions of other statements and trigger bodies.

Resolution must check the bound columns, including outer offsets. A
subquery can use the statement database only when the earlier updates
cannot change its answer. Check this property in Lean. Keep name traces,
diagnostic order and the law-free execution root of ADR 0036. Exercise
the model examples, native comparisons, rejection cases and frozen verdict.
The scalar count extension needs upstream evidence for SET and correlation.
