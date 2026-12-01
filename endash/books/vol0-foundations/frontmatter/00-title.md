<a id="edition-notice"></a>

## Volume 0 — `endash` Direct-Kernel Foundations Edition (`1.3.0-endash`)

This monograph is **Volume 0** of the multi-volume `endash` series:
*Functorial Type Theory: Univalent Foundations for Mathematics*. The
`WalkingEnd`/`Nat` encode–decode argument remains its mathematical centre.
Around it:

1. a **first spiral** (Chapters 1–8) develops `endash`'s direct `Q`-free
   normalization-by-evaluation (NbE) kernel, bunched contexts `,` / `;`,
   bitstream dualities `{ diff, tail }`, directed families, univalence,
   induction, and the `WalkingEnd` calculation;
2. a **second spiral** (Chapters 9–17) develops Došen cut elimination (including
   the raw product-projection functor cut), ordinary and univalent category
   theory, dagger structure, Karoubi idempotent completion $\mathrm{Idem}(\mathcal{C})$,
   the Structure Identity Principle (`SIP`), Rezk completion, semantic end/coend
   weighted limits and colimits, Grothendieck fibrations $\int_{\mathcal{C}} P$
   with straightening–unstraightening, computational directed join $A \star B$,
   and the Cone–Coslice adjunction;
3. a **third spiral** (Chapters 18–24) follows Yoneda's probes through
   presheaves, sieves, effective descent cocycles, and `0`-axiom `Sheafify` cover
   completion into constructive algebraic geometry, proving $\Gamma(\mathbb{P}^1_R, \mathcal{O}) \simeq R$,
   non-affineness $\Gamma(\mathbb{P}^1_{\mathbb{F}_2}) \not\simeq \Gamma(\mathbb{A}^1_{\mathbb{F}_2})$,
   and LCF-certified twisting-sheaf Čech cohomology $H^i(\mathbb{P}^1_k, \mathcal{O}(n))$;
4. a **fourth spiral** (Chapters 25–28) returns from directed motion to its
   groupoidal realization via the Circle ($\pi_1(S^1) \simeq \mathbb{Z}$),
   source-functorial `Groupoidify` with the full `Groupoidify ⊣ Path`
   adjunction, and `GrayCat` lax interchangers;
5. a **fifth spiral** (Chapter 29) constructs variable-dimensional dependent
   simplices, simplicial/cubical codegeneracies, mixed-variance `homdc`, and
   groupoidal Kan box fillers;
6. a **sixth spiral** (Chapter 30) develops monads, Cartesian products,
   $\Sigma_u \dashv u^* \dashv \Pi_u$, Frobenius reciprocity, and HoTT
   `Pushout` / `Trunc0` higher inductive types;
7. a **seventh spiral** (Chapter 31) constructs `AbelianCat` homology, the
   general 6-Term Snake Lemma, the Long Exact Sequence, and LCF-certified
   `BigInt` Smith Normal Form / Gröbner / syzygy computations;
8. an **eighth spiral** (Chapter 32) establishes classical Lean 4
   `Init.Data.List` subsumption via `ListCat(C)` together with exploratory
   directed cone spectra ($L_1 : \mathsf{Cat}_+ \to \mathsf{Cat}^{\langle\to\rangle} \dashv R_1$
   and relative cone-pair cohomology $H^1(\mathrm{Cone}(\mathrm{Bool}), \mathrm{Bool}; \mathbb{Z}) \simeq \mathbb{Z}$); and
9. a **ninth spiral** (Chapter 33) develops constructive finite combinatorics
   (`Fintype1`, Pigeonhole, finite cardinalities, Pascal binomials, commutative
   `finFold`), permutations with intrinsic homomorphic sign $\mathrm{sgn}$ and
   alternating groups $A_n$, and Bezem–Buchholtz–Cagne–Dundas–Grayson univalent
   loop groups $(BG, \mathrm{sh}_G)$ paired with small directed deloopings $BM$,
   principal $G$-torsors, the First Isomorphism Theorem, Orbit–Stabilizer,
   Lagrange's Theorem, and Burnside's Orbit-Counting Lemma, handing off directly
   to **Volume I: Synthetic & Computational Higher Algebra**.

The foundational convention is strict public functors in `StrictCat(u)`,
conventional lax transformations in `Transf(±)` / `GrayCat(u)`, Cartesian
coefficient categories $\mathsf{Cat}_{\mathrm{cart}}$ for directed families,
2-periodic `Sigma(±)`, and direct `Q`-free dependent `Hom_d` (`homd` /
`homdc`) evaluated natively by NbE. The active `0`-axiom `endash` kernel and
standard library (`endash/src/` and `endash/stdlib/en/`) are the mathematical
authority whenever prose and code disagree.

Book record: [10.5281/zenodo.21544186](https://doi.org/10.5281/zenodo.21544186).
Code and source: [github.com/hotdocx/emdash](https://github.com/hotdocx/emdash).
The [bibliographic self-reference](#ref-emdash-book) identifies this volume.

Copyright © 2026 the emdash and endash contributors. Except where separately
identified, the book text is licensed under CC BY-SA 3.0. See
[Credits and Third-Party Attribution](#book-credits) and the source files
`CREDITS.md` and `LICENSE.md`.

> **Formal status — scope boundary.** Every `checked` claim in `evidence.json`
> resolves to an axiom-free (`0`-axiom) `endash` declaration and an executable
> test suite. Global metatheorems (confluence, strong normalization, and
> semantic soundness of arbitrary future extensions) remain explicitly labeled
> `research-boundary` in Appendix G.7.
