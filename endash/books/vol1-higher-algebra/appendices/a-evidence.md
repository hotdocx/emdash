<a id="appendix-evidence"></a>

# Appendix A. Volume I `endash` Evidence Register

Every `<!-- evidence:CLAIM-ID -->` marker in Chapters [1](#chapter-1)–[18](#chapter-18)
resolves to an entry in `books/vol1-higher-algebra/evidence.json` (`62 / 62`
claims `checked` with `0` axioms, paired with **`38 / 38` (`100%`) `proved-0-axioms`**
entries in `books/catalogs/lurie-ha-map.json`). During `endash book check` and
`endash book build`, the compiler loads every referenced module into a fresh
`ModuleLoader`, verifies that every owner declaration on `checked` and
`formal-consequence` rows exists in `GlobalEnv` with `printAxioms === []`
(**zero** postulated axioms and **zero** `sorry` holes), confirms that every
reviewer test suite exists under `endash/tests/`, checks that no claim in
`evidence.json` is orphaned from the prose, and generates the complete
traceability table below.

Any future rows marked **`research-boundary`** (such as higher cyclotomic spectra
or global derived algebraic geometry stacks planned for Volume II) deliberately
carry zero purported owners so future formalization targets remain cleanly
separated from `0`-axiom checked theorems.

<!-- generated:book-evidence-table -->
