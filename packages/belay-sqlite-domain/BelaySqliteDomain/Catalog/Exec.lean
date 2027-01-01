module -- shake: keep-all

public import BelaySqliteDomain.Catalog.CatalogData
public import BelaySqliteDomain.Catalog.DatabaseData
public import BelaySqliteDomain.Catalog.Schemas
public import BelaySqliteDomain.Catalog.TriggerBindings
public import BelaySqliteDomain.Catalog.TriggerOrder

/-! Executable clients get schema data and row constraints without the separate lookup and admission proofs. -/
