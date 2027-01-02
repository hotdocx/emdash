<a id="preface"></a>

# Preface: Choice-Free Schemes, Functor of Points, and Certified Projective Geometry

**Reading this volume with Endash 0.5.0.** The new kernel checks
computational paths, univalence and directed families in the same
environment. This preliminary edition retains evidence from the
preceding release. Examples using strict path categories, the earlier
classifier of spaces or free inversion may still require migration.
The full book audit on this kernel is pending. For a checked starting
point, run `endash check Foundations.Winding`.

Classical presentations of Grothendieck's scheme theory ([Grothendieck–Dieudonné 1960–1967](#ref-ega);
[Hartshorne 1977](#ref-hartshorne); [Stacks](#ref-stacks)) build $\mathrm{Spec}(A)$
out of prime ideals $\mathfrak{p} \subset A$, using Krull's theorem (`Classical.choice` /
Zorn's lemma) even to prove that a non-trivial commutative ring has a single point!
While prime-ideal spectra are indispensable for classical Krull dimension, making
prime ideals the *sole* computational substrate of formalized algebraic geometry
imposes severe friction: stalks localize at non-constructive primes, evaluating a
morphism on rational points requires translating back to ring homomorphisms, and
computing projective invariants such as Hilbert polynomials or arithmetic genera
by bare Peano induction becomes infeasible on space curves like the twisted cubic
in $\mathbb{P}^3$.

**Volume II** of the `endash` monograph series resolves this tension by uniting
three complementary perspectives inside one `0`-axiom, `0`-`Classical.choice`,
`0`-`native_decide` kernel (@vol0[chapter-20], @vol0[chapter-23], @vol1[chapter-10],
@vol1[chapter-11]):

1. **From points to sections.** An affine represented by $A$
   assigns $\mathrm{Hom}_{\mathrm{CAlg}}(A,R)$ to a test ring
   $R$ (@ega[I.1.1] / @stacks[01I7]). Its principal open tests
   the invertibility of the image of $f$ (@ega[I.1.3] /
   @stacks[00E0] / @vol0[chapter-21]). Representability needs
   the specified localization. For the two-chart calculation
   we supply transition data and compare sections on the
   overlap (`GluedQCohP1`, `PicGluedP1`, `Omega1P1Sections`).

2. **Direct Reuse of Volume 0 & Volume I Infrastructure.** Rather than re-proving
   homological or infinitesimal foundations for schemes from scratch, Chapter 2
   instantiates Volume I's dualizable $\leftrightarrow$ f.g. projective module
   equivalence (@vol1[chapter-10], @ha[7.2.2.7]) and Volume 0's univalent
   symmetry torsors (@vol0[chapter-33], @symmetry[7.4]); Chapter 3 glues Volume I's
   Kähler differentials $\Omega^1_{B/A}$ (@vol1[chapter-11], @ha[7.3.4.14]) via
   the Leibniz unit-inversion identity $d(t^{-1}) = -t^{-2}\,dt$ to obtain
   $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$, the Euler exact sequence,
   Riemann–Roch, and algebraic Serre duality.
3. **LCF-Certified Gröbner Hilbert–Serre Polynomials & Finite-Field Arithmetic Geometry.**
   Chapter 4 pairs homogeneous projective ideals $I \subseteq \mathbb{Q}[x_0, \dots, x_n]$
   with the browser-safe LCF engine `src/cas/hilbert_proj_ag.ts` (`by cas_hilbert`),
   certifying reduced `degrevlex` Gröbner bases, Buchberger S-pair reductions,
   Macaulay initial-ideal Hilbert functions, and exact **Hilbert–Serre binomial
   polynomials** inside `src/check.ts`—cleanly separating genus-$1$ plane elliptic
   cubics from genus-$0$ space twisted cubics—while Chapter 5 connects Volume 0's
   `Fintype1` combinatorics to Weil's finite-field point counts (including the
   7-point Fano plane $\mathbb{P}^2(\mathbb{F}_2) \simeq \mathrm{Fin}\,7$) and
   Hasse–Weil Zeta rationality & functional equation.
