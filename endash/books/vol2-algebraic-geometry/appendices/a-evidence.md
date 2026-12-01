<a id="appendix-evidence"></a>

# Appendix A. Volume II `endash` Evidence Register

Every `<!-- evidence:CLAIM-ID -->` marker in Chapters [1](#chapter-1)–[14](#chapter-14)
and [Appendix B](#appendix-b) resolves to an entry in
`books/vol2-algebraic-geometry/evidence.json` (`52 / 52` claims `checked` with
`0` axioms, paired with **`40 / 40` (`100%`) `proved-0-axioms`** entries in
`books/catalogs/stacks-ega-map.json`). During `endash book check` and
`endash book build`, the compiler loads every referenced module into a fresh
`ModuleLoader`, verifies that every owner declaration on `checked` and
`formal-consequence` rows exists in `GlobalEnv` with `printAxioms === []`
(**zero** postulated axioms and **zero** `sorry` holes), confirms that every
reviewer test suite exists under `endash/tests/`, checks that no claim in
`evidence.json` is orphaned from the prose, and generates the complete
traceability table below.

<!-- generated:book-evidence-table -->
