module -- shake: keep-all
public import Belay.Sqlite.Model.Catalog.DatabaseKeys
public import Belay.Sqlite.Model.Catalog.StoredRows
public import Belay.Sqlite.Model.Catalog.ForeignKeyMapping

public import Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.CatalogDrop
public import Belay.Sqlite.Model.Catalog.CatalogObjects
public import Belay.Sqlite.Model.Catalog.Checks
public import Belay.Sqlite.Model.Catalog.ColumnDefault
public import Belay.Sqlite.Model.Catalog.Database
public import Belay.Sqlite.Model.Catalog.DatabaseFacts
public import Belay.Sqlite.Model.Catalog.ReportedTypes
public import Belay.Sqlite.Model.Catalog.ForeignKeys
public import Belay.Sqlite.Model.Catalog.Keys
public import Belay.Sqlite.Model.Catalog.ParentKeyLookup
public import Belay.Sqlite.Model.Catalog.ParentKeys
public import Belay.Sqlite.Model.Catalog.RowConstraints
public import Belay.Sqlite.Model.Catalog.StrictTypeChecks
public import Belay.Sqlite.Model.Catalog.StrictTypes
public import Belay.Sqlite.Model.Catalog.Triggers
public import Belay.Sqlite.Model.Catalog.TypeAffinity

/-! Executable clients get schema data and row constraints without the separate lookup and admission proofs. -/
