module -- shake: keep-all

public import Belay.Sqlite.Model.Catalog.CatalogDropLaws
public import Belay.Sqlite.Model.Catalog.CatalogLaws
public import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
public import Belay.Sqlite.Model.Catalog.DatabaseLaws
public import Belay.Sqlite.Model.Catalog.Exec

/-! Proof clients get the catalog and its lookup and admission laws. Executable clients import Catalog.Exec. -/
