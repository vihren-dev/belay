# Import SQLite databases

Created 2026-12-19. In progress.

An optional Lake package must expose Database.fromFile and fromBytes
and structured try variants. Both yield the existing validated Database.
A pinned leansqlite reader extracts a consistent native image. Use
sqlite3_deserialize with owned memory for bytes. Keep SQLite out of
the model and ordinary Belay dependency graph. Preserve physical rowids,
storage classes and catalog order. Recognize implicit indexes. Never
execute arbitrary schema text or replay rows through INSERT. Decline
unsupported shapes. Follow ADR 0036 and the pinned model profile.

An external Lean consumer must compare file and memory imports against
the expected contents of multiple tables, including binary values, and
reject malformed images. The dependent automatic-key change must verify
recovery of deleted id 44 and allocation of 45. Keep the tests focused.
Check ordinary builds, Nix verification and the public documentation.
