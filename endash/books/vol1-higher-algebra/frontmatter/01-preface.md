<a id="preface"></a>

# Preface: Why Synthetic & Computational Higher Algebra?

**Reading this volume with Endash 0.5.0.** The new kernel checks
computational paths, univalence and directed families in the same
environment. This preliminary edition retains evidence from the
preceding release. Examples using strict path categories, the earlier
classifier of spaces or free inversion may still require migration.
The full book audit on this kernel is pending. For a checked starting
point, run `endash check Foundations.Winding`.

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
2. **The heart of a t-structure.** Chapter 3 assembles an abelian
   category from a t-structure and specified heart data
   (@ha[1.2.1.11]). It applies the universal properties of
   kernels and cokernels from @vol0[chapter-31] and studies
   homomorphisms between groups represented by heart objects.
   Applying the window theorem also needs short exact rows
   and the corresponding commutative squares.

3. **LCF-Certified Computer Algebra Across the Kernel Boundary.** Synthetic
   universal properties tell us *what* $\mathrm{Ext}^n_R(M, N)$ and an
   Atiyah–Hirzebruch spectral sequence page $E_r^{p,q}$ mean; `endash`'s untrusted
   `BigInt` computer-algebra system (`by cas_ext`, `by cas_spectral_seq`,
   `by cas_ext_mul`, `by cas_bar_tor`, `by cas_hochschild`, `by cas_cotangent`)
   computes explicit Smith Normal Form invariants, Schreyer syzygies, cocycle
   chain-map lifts, Kronecker Bar/Hochschild cycles, and symbolic polynomial
   Jacobians and hands witness matrices to the proof checker.
   The conclusion is the checked proposition. For example a
   basis change can be proved without establishing a Smith
   normal form. The tests include invalid witnesses (`NC-10b`,
   `NC-13b`, `NC-14b`, `NC-15b`, `NC-16b`).

Together, **Artefact 1** (`books/catalogs/lurie-ha-map.json`), **Artefact 2**
(`stdlib/en/HigherAlgebra/*.en` and `src/{stdlib,cas}/*`), and **Artefact 3**
(Volume 0 + this Volume I monograph) form a closed, machine-audited triangle
ready to scale across the long-horizon *Higher Algebra* program.
