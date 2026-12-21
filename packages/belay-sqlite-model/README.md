# belay-sqlite-model

The Lean model of SQLite that the verifier checks migrations against. The source is grouped by
concept (`Bags`, `Catalog`, `Certificates`, `Expressions`, `Forms`, `Mutation`, `Query`,
`Resolution`, and `Values`), with execution state and rules under `Execution`.

## Public roots

The Lake package exposes four roots.

| Root | Use |
| --- | --- |
| `Belay.Sqlite.Model` | The model and its proof API. |
| `Belay.Sqlite.Model.Exec` | Executable model definitions without the proof modules. |
| `Belay.Sqlite.Model.Finders` | Bounded searches used to choose model witnesses. |
| `Belay.Sqlite.Model.Codec` | Structural JSON codecs for model inputs and outputs. |

Use `Exec` for model computation and `Codec` for transport. The full model root includes the
proof API. The classifier imports `Exec` to avoid loading separate law modules.

## File names

File suffixes identify the contents of each module.

| Suffix | Contents |
| --- | --- |
| `Laws` | Theorems about the executable model, such as `StoreValueLaws.lean` or `PreservationLaws.lean`. |
| `Spec` | Theorems about name resolution, such as `PrepareSpec.lean` or `RowSpec.lean`. |
| `Examples` | Checked examples (`#guard`, `example`) of the model or of resolution. |

A file without one of these suffixes holds definitions. It can also hold the theorems
about those definitions that other definitions in the same file need.
