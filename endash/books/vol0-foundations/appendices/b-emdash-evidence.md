<a id="appendix-evidence"></a>

# Appendix B. `endash` Evidence Register

The prose cites stable evidence IDs (`<!-- evidence:... -->`) rather than
brittle line numbers. Behind this appendix, `books/vol0-foundations/evidence.json`
maps every claim ID to its status, its active `0`-axiom `endash` declarations
(`{ "module", "symbol" }`), and its independent executable test suite
(`endash/tests/*.test.ts`). During book compilation (`endash book build`), the
evidence table below is generated directly from `evidence.json` after verifying
every witness against the kernel-checked `GlobalEnv` (`printAxioms === []`).

An **owner** is a kernel-checked `0`-axiom declaration in one of `endash`'s
standard-library modules. A **reviewer** is an executable test file under
`endash/tests/` that exercises both positive computations and negative soundness
controls (`NC-1` through `NC-14c`). Rows labeled **`research-boundary`** or
unformalized **`mathematical-development`** deliberately carry no purported
proof owner so open metatheory is never conflated with kernel-checked theorems.

The **MathOps** authority chain is strictly one-way:

```text
trusted NbE kernel -> 0-axiom GlobalEnv owner -> test reviewer -> evidence.json -> book HTML/Blueprint
```

Downstream rendering and SHA-256 receipts audit synchronization and prevent
drift, while mathematical truth rests solely on `endash`'s ~2,690-LOC trusted
kernel.

> **Formal status — checked.** This appendix describes traceability; the
> [accompanying `endash` codebase](#ref-endash-artifact) remains the proof
> authority, and `endash book check` validates every row before generating the
> table below.

<!-- generated:book-evidence-table -->
