<a id="appendix-evidence"></a>

# Appendix A. Volume III `endash` Evidence Register

Every `<!-- evidence:CLAIM-ID -->` marker in Volume III resolves to an entry in
`books/vol3-higher-computability/evidence.json` verified with `printAxioms === []`
(`0` axioms), paired with `books/catalogs/higher-computability-map.json`. During
`endash book check` and `endash book build`, the compiler verifies every owner
declaration in `GlobalEnv`, confirms every reviewer test suite under
`endash/tests/`, rejects orphaned claims, and generates the traceability table
below.

<!-- generated:book-evidence-table -->
