# Values: values and functions

The division for the operations on SQL values and the built-in functions.

The following directories define value operations.

- [Core](Core/README.md) defines value types, identifiers, operators, counters and execution profiles.
- [DateTime](DateTime/README.md): dates and times: the parser of time values, the modifiers, and the
  conversion to and from Julian days.
- [Json](Json/README.md): JSON: JSON text, JSONB bytes, the JSON functions and the JSON table
  functions.
- [Scalar](Scalar/README.md): scalar values and functions: text, numbers, conversion by affinity,
  `printf`, LIKE and GLOB.

Import `Belay.Sqlite.Model.Values.Exec` for executable operations. Import
`Belay.Sqlite.Model.Values` to use their laws as well.
