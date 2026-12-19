# Native import status

Created 2026-12-19. DONE. See [task](20261219-native-import.task.md)
and [ADR 0036](../docs/adr/adr-0036-concept-modules-and-encapsulation.md).
Base #576. Related code includes Program/Script, the grammar translator,
Catalog/DatabaseData and the optional packages/belay-sqlite-native.

The external consumer in tests/native-import checks both entry points
on sparse rowids, a UNIQUE index, an explicit index, a view, all five
storage classes and a damaged image. The Nix test-native-import report
passed. Nix scc 3.7.0 measured 233 additional maintained Lean lines.
The pinned resolver rejects declared rowid aliases, so no scratch table
rename is needed. The reader uses one read transaction and a private
SQLite-owned buffer for bytes. The pointer bridge uses the pinned
binding's statement handle for length-aware UTF-8 extraction.

Review identified a risk in TEXT to BLOB conversions for UTF-16 databases.
Limit import to UTF-8. Match every statement constructor, improve diagnostics
and document CI selection. The Nix external consumer passed with additional
empty, WAL, UTF-16 and WITHOUT ROWID cases. Nix scc now measures 248 extra
lines, 214 in packages and 34 in tests.

The follow-up review led to clearer diagnostics, explicit layering rules
and checks for inaccessible paths and missing headers. The Nix native
import consumer and locked verdict passed. The final Nix scc delta is
253 lines, including 39 test lines.

The source inventory caught an unclassified external consumer. It now
belongs to the Nix package category. All 613 source tests passed.

Final Nix verification passed test-native-import, test-pr, test-full,
test-scheduled-checks and all 114 test-nix checks. The locked verdict
across 62 corpora has 5,824 agreements, 2,102 unsupported cases and
zero disagreements. The optional package leaves the ordinary model
predictions unchanged.
