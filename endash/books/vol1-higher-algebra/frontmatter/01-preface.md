<a id="preface"></a>

# Preface: Why Synthetic & Computational Higher Algebra?

In classical set-theoretic homotopy theory, formalizing Lurie's *Higher Algebra*
([Lurie 2017](#ref-lurie-ha)) begins with a formidable combinatorial tax. Before
stating what a stable $\infty$-category is, one must build simplicial sets, inner
Kan horn fillers $\Lambda^n_k \hookrightarrow \Delta^n$, Joyal's model structure,
marked simplicial sets, and hundreds of pages of straightening/unstraightening
machinery—routinely invoking `Classical.choice` to pick horn fillers and
inverses that carry no computational content.

Functorial Type Theory (@vol0[prologue], @vol0[chapter-1], @vol0[chapter-2])
changes the starting point:

1. **Synthetic Higher Groupoids and Categories.** Ambient groupoids in `Grpd(u)`
   already carry higher identity paths, univalence (`ua`, `coe`, @vol0[chapter-4]),
   and higher inductive colimits (`Circle`, `Pushout`, `Trunc0`, @vol0[chapter-26],
   @vol0[chapter-30]), while `StrictCat(u)` and `GrayCat(u)` provide native
   directed morphisms, functorial variables $\mathbf{x} :^f A$, and Došen
   composition spines without encoding simplices first.
2. **Direct Instantiation of Volume 0 Foundations.** Rather than rebuilding
   homological algebra from scratch for stable $\infty$-categories, Chapter 3
   proves that the heart $\mathcal{C}^\heartsuit = \mathcal{C}_{\ge 0} \cap \mathcal{C}_{\le 0}$
   of a t-structure (@ha[1.2.1.11]) directly inhabits Volume 0's `AbelianCat`
   (@vol0[chapter-31]). Every theorem proved once in Volume 0—monic kernels,
   epic cokernels, biproduct $\eta$-decomposition, $\mathrm{Coim}(f) \simeq \mathrm{Im}(f)$,
   the 6-Term Snake Lemma, and the Long Exact Sequence—transfers immediately to
   $\mathcal{C}^\heartsuit$ with zero axioms.
3. **LCF-Certified Computer Algebra Across the Kernel Boundary.** Synthetic
   universal properties tell us *what* $\mathrm{Ext}^n_R(M, N)$ and an
   Atiyah–Hirzebruch spectral sequence page $E_r^{p,q}$ mean; `endash`'s untrusted
   `BigInt` computer-algebra system (`by cas_ext`, `by cas_spectral_seq`,
   `by cas_ext_mul`, `by cas_bar_tor`, `by cas_hochschild`, `by cas_cotangent`)
   computes explicit Smith Normal Form invariants, Schreyer syzygies, cocycle
   chain-map lifts, Kronecker Bar/Hochschild cycles, and symbolic polynomial
   Jacobians and hands concrete witness matrices across the ~17.1k-LOC trusted
   kernel boundary (`declareTheorem`). A bug in the CAS can never produce a
   false theorem (`NC-10b`, `NC-13b`, `NC-14b`, `NC-15b`, `NC-16b`).

Together, **Artefact 1** (`books/catalogs/lurie-ha-map.json`), **Artefact 2**
(`stdlib/en/HigherAlgebra/*.en` and `src/{stdlib,cas}/*`), and **Artefact 3**
(Volume 0 + this Volume I monograph) form a closed, machine-audited triangle
ready to scale across the long-horizon *Higher Algebra* program.
