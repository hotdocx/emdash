<a id="appendix-evidence"></a>

# Appendix B. `endash` Evidence Register

The prose cites stable evidence IDs (`<!-- evidence:... -->`) rather than
brittle line numbers. Behind this appendix, `books/vol0-foundations/evidence.json`
maps every claim ID to its status, its active `0`-axiom `endash` declarations
(`{ "module", "symbol" }`), and its independent executable test suite
(`endash/tests/*.test.ts`). During book compilation (`endash book build`), the
evidence table below is generated directly from `evidence.json` after verifying
every witness against the kernel-checked `GlobalEnv` (`printAxioms === []`).

An **owner** is a declaration checked without additional axioms.
A **reviewer** is an independently registered test that exercises a
specified calculation or boundary. Registration and mathematical
coverage are different questions. For example the kernel checks
the specialization of Yoneda to a set-valued diagram with a set
hypothesis. A neighboring discussion of other targets does not
inherit the theorem by proximity.

Read the **statement** column for the checked scope. The source
register also retains earlier mathematical context where that
discussion extends beyond the statement. A note marked *mathematical
development* explains the additional argument or hypothesis. The
associated identifier locates checked ingredients. Open research
boundaries have no purported proof owners.

The **MathOps** authority chain is strictly one-way:

```text
trusted NbE kernel -> 0-axiom GlobalEnv owner -> test reviewer -> evidence.json -> book HTML/Blueprint
```

The [codebase](#ref-endash-artifact) supplies the definitions
and proofs. Book compilation checks references against that
environment. A rendering receipt establishes which inputs were
used. The rules of Core, including the higher inductive signatures,
remain part of the trusted mathematical assumptions.

<!-- generated:book-evidence-table -->
