# Stable count assignments

DONE.

Accept a self-reading scalar count in an UPDATE assignment. SQLite
3.51.0 e_update-1.5.4 sets two cells and uses count(*)+2. Its hidden
rowid predicate is a separate restriction. Exercise the same update with
a declared key. Combine the coverage of correlated scalar SET in
subquery-1.2, correlated count in subquery-3.3.5 and a correlated read
of the target in update-11.4. Exercise a count of preceding rows with
a filter in SET and the same filter on the outer row. Counts must use the number of qualifying rows
even if
earlier assignments changed other cells. Arithmetic may use the count,
constants and parameters. Reject changing inputs, selection of an
arbitrary row, grouping and nested queries.

Test native results and errors, empty and populated tables, wrong
observations and the frozen predictions. Prove the count result
independence in Query. Keep the existing evaluator and ADR 0036
boundaries. ResultColumns resolves a bare aggregate differently from
an aggregate used inside arithmetic.
