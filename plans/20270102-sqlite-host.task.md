# P7.1 · Public connection programs · 2027-01-02

DONE. This covers the ordinary application host only.

The same public Sql program must run on the standalone SQLite engine,
including adaptive applications with bound inputs. Preserve request
identity, reply order, SQL errors, the attempted request on a gap,
branch-specific successor state and the shared external clock. Run the
entire client with one evaluator. A checked replay must witness a permitted
trace, including when a gap and a response are both possible.

Check the seven application claims in the production acceptance contract
X07 on the actual SQL client and compare it with the original. Check the
complete interaction rule, executable imports, installation, public
documentation, proof regressions and unchanged locked verdict. Measure
implementation and proof reuse separately. Keep the existing prediction
route and multi-schema and multi-handle APIs in place pending their own
P7 comparisons. This delivery does not authorize retirement.
