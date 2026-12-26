module -- shake: keep-all

public import Belay.Sqlite.Model.Catalog.CanonicalCreate
public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
public import Belay.Sqlite.Model.Catalog.Schemas
public import Belay.Sqlite.Model.Catalog.TriggerBindings
public import Belay.Sqlite.Model.Catalog.TriggerOrder

/-! Executable clients get schema data and row constraints without the separate lookup and admission proofs. -/
