import Lake
open Lake DSL

package belaySqliteNative

require belaySurface from "../belay"
require leansqlite from git "https://github.com/leanprover/leansqlite" @ "fed8102bf2d68d7eb1b1ec6c784cc1e0126584b7"

/-- Compile the image bridge against the reader's own SQLite header. -/
target image.o pkg : System.FilePath := do
  let some reader := (← getWorkspace).findPackageByName? `leansqlite
    | error "The SQLite reader is missing. Run lake update."
  let src ← inputTextFile (pkg.dir / "image.c")
  let includes := #["-I", (← getLeanIncludeDir).toString, "-I", (reader.dir / "bindings").toString]
  buildO (pkg.buildDir / "image.o") src includes #["-fPIC"] (extraDepTrace := getLeanTrace)

/-- Link the bridge only for callers of the optional native package. -/
extern_lib belayImage pkg := do
  let obj ← image.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "belayImage") #[obj]

@[default_target]
lean_lib BelayNative where
  roots := #[`Belay.Sqlite.Native]
