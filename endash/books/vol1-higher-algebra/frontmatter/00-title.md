<a id="edition-notice"></a>

## Volume I — `endash` Synthetic & Computational Higher Algebra (`1.1.0-endash`)

**Foundations review, 29 December 2026.** The edition number
identifies the original volume. The current text distinguishes
chosen categorical operations, proofs about them and computations
on particular examples. For the strict and weak mapping profiles
see @vol0[chapter-28] and @vol0[chapter-29], Section 29.11.

This monograph is **Volume I** of the machine-checked `endash` series, building
directly on **Volume 0** (*Functorial Type Theory: Univalent Foundations for
Mathematics*, `1.3.0-endash`, @vol0[edition-notice]). Where Volume 0 established
the `Q`-free normalization-by-evaluation (NbE) kernel, bunched contexts, bitstream
dualities, directed families, Yoneda, Karoubi completion (@vol0[chapter-14]),
Coends, Kan extensions, & Grothendieck fibrations (@vol0[chapter-13],
@vol0[chapter-16]), `Sheafify`, `Groupoidify`, `JoinCat`, HoTT `Pushout`/`Trunc0`,
`AbelianCat` homological algebra (@vol0[chapter-31]), and constructive finite
combinatorics, homomorphic permutation signs, & univalent symmetry (@vol0[chapter-33]),
Volume I develops the synthetic and computational counterpart of Chapters 1–7 of
Jacob Lurie's *Higher Algebra* ([Lurie 2017](#ref-lurie-ha)) cross-referenced
simultaneously across all six primary references—*Kerodon*
([Lurie, Kerodon](#ref-kerodon)), *The Stacks Project* ([Stacks](#ref-stacks)),
Cisinski's *Synthetic Category Theory* ([Cisinski](#ref-cisinski)), Lean 4
*Mathlib* ([Mathlib](#ref-mathlib)), and Bezem–Buchholtz–Cagne–Dundas–Grayson
*Symmetry* ([Bezem et al. 2025](#ref-symmetry-book)):

1. **Chapter 1** ([Pointed Spaces, Wedge & Smash Products, and $\Omega$-Spectra](#chapter-1))
   constructs pointed groupoids, disjoint basepoints $T_+ \dashv \mathrm{Forget}_*$,
   pointed wedge $X_* \vee Y_*$, smash product $X_* \wedge Y_*$, unit
   $S^0_* \wedge X_* \simeq_* X_*$, the smash–mapping adjunction
   $\mathrm{Map}_*(X_* \wedge Y_*, Z_*) \simeq \mathrm{Map}_*(X_*, \mathrm{Map}_*(Y_*, Z_*))$
   (@ha[4.8.2.11] / @kerodon[01B2]), circle-smash suspension
   $\Sigma_* X_* \simeq_* S^1_* \wedge X_*$, $\Omega$-spectra $\mathsf{Sp}$, and
   generalized cohomology $E^n(T) \simeq [\Sigma^\infty T_+, \Sigma^n E]_{\mathsf{Sp}} \simeq \pi_{-n}\mathrm{map}_{\mathsf{Sp}}(\Sigma^\infty T_+, E)$
   (@ha[1.4.2.1] / @kerodon[0070]);
2. **Chapter 2** ([Stable Categories, Exact Functors, and the Triangulated Homotopy Category $h\mathcal{C}$](#chapter-2))
   takes specified stable mapping data for $(\infty,1)$-categories (@ha[1.1.1.9] / @kerodon[006P]),
   triangles with two adjacent zero composites (@ha[1.1.2.8] / @kerodon[017D]), Eckmann–Hilton
   `AbGroup` enrichment on $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$ (@ha[1.1.2.14] / @kerodon[017G]),
   exact functors (@ha[1.1.4.1] / @kerodon[0180]), supplied rotation and
   octahedral cofiber composition (@ha[1.1.2.10] / @kerodon[017F]), and the
   Verdier triangulated category structure on $h\mathcal{C}$ (@ha[1.1.3.6] / @kerodon[017R]);
3. **Chapter 3** ([t-Structures and the Abelian Heart Theorem](#chapter-3))
   formalizes Beilinson–Bernstein–Deligne / Lurie t-structures (@ha[1.2.1.1] / @kerodon[019D]),
   degree-shift non-collapse ($A \in \mathcal{C}^\heartsuit \to A[1] \in \mathcal{C}_{\le 0} \to A \simeq 0$),
   and the heart construction with specified kernel, cokernel and
   normality data (@ha[1.2.1.11] / @kerodon[019L]). These inputs
   give Volume 0's `AbelianCat` (@vol0[chapter-31]). A separate
   argument applies the snake calculation to representable groups.

4. **Chapter 4** ([Massey Exact Couples and Certified Spectral Sequences](#chapter-4))
   develops categorical Massey exact couples ($d_r = j \circ k$, $d_r^2 = 0$,
   derived page $E_{r+1}$, @ha[1.2.2.1] / @kerodon[019Z]) paired with LCF-certified
   Universal Coefficient (`UCSS`) and Atiyah–Hirzebruch (`AHSS`) spectral
   sequence torsion computations (`by cas_spectral_seq`) on $S^1$, $T^2$,
   $\mathbb{R}P^2$, $\mathbb{C}P^2$, and 2-periodic $KU^*(\mathbb{R}P^2)$;
5. **Chapter 5** ([Projective Resolutions and Multiplicative Graded `Ext` Algebras](#chapter-5))
   bridges stable `Ext` to classical projective resolutions (@ha[1.3.2.7] / @kerodon[01A8],
   `by cas_ext`) and establishes LCF-certified **multiplicative graded `Ext`
   Yoneda-product algebras** (@ha[1.1.2.15] / @kerodon[017P], `by cas_ext_mul`),
   separating polynomial $\mathbb{F}_2[v]$ over $\mathbb{F}_2[x]/(x^2)$
   ($v \smile v \neq 0$) from exterior Koszul $\Lambda_{\mathbb{F}_2}(e_1, e_2)$
   over $\mathbb{F}_2[x,y]$ ($e_1^2 = e_2^2 = 0$, $e_1 \smile e_2 \neq 0$);
6. **Chapter 6** ([Localization, Constructive Heart Kernels, and Dold–Kan](#chapter-6))
   develops Gabriel–Zisman calculus of fractions $W^{-1}\mathcal{C}$ (@stacks[04VB] /
   @cisinski[10.3] / @mathlib[CategoryTheory.Localization]),
   reflective Bousfield localization, chain-complex quasi-isomorphism 2-out-of-3
   (@ha[1.3.4.1] / @kerodon[01AD]), constructive heart truncated kernels and cokernels
   ($\ker_\heartsuit f := \tau_{\ge 0}\mathrm{fib}(f)$, @ha[1.2.1.10] / @kerodon[019K]),
   and the bounded constructive **Dold–Kan correspondence** $N \rightleftarrows \Gamma$
   (@ha[1.2.3.7] / @kerodon[007N]);
7. **Chapter 7** ([Symmetric Monoidal Categories, Day Convolution, and Monoidal Spectra](#chapter-7))
   formalizes monoidal, braided, symmetric, and closed monoidal categories
   (@ha[2.1.3.1] / @stacks[0FFK]), **Day convolution** $(F \circledast G)(d)$ with unit,
   symmetry, and internal Hom (@ha[2.2.6.2] / @kerodon[01B8]), and the symmetric
   monoidal smash product on $\mathsf{Sp}$ with sphere unit $\mathbb{S} := \Sigma^\infty S^0_*$
   (@ha[7.1.1.5] / @kerodon[01C0]);
8. **Chapter 8** ([Algebras, Modules, Relative Tensor Products, and Barr–Beck Monadicity](#chapter-8))
   constructs associative algebras $\mathrm{Alg}(\mathcal{C})$ (HA §4.1.2),
   commutative algebras $\mathrm{CAlg}(\mathcal{C})$ with tensor coproducts
   $A \otimes B$ (@ha[3.2.4.7] / @kerodon[01BN]), left/right/bimodules, the **relative
   tensor product $M \otimes_A N$** and scalar extension/restriction
   $S \otimes_R - \dashv \mathrm{Res}^S_R$ (@ha[4.4.2.8] / @kerodon[01BA]), and
   **split-coequalizer Barr–Beck monadicity** with the **Beck–Chevalley mate
   transformation** (@ha[4.7.3.5] / @kerodon[01C5] / @stacks[09V6]);
9. **Chapter 9** ([Two-Sided Bar Constructions, Derived Tensor $\mathrm{Tor}^A_*$, and Hochschild Homology](#chapter-9))
   pairs the normalized two-sided Bar complex $B_\bullet(M, A, N)$ (@ha[4.4.2.8]) and
   cyclic Hochschild complex $C_\bullet(A, A)$ (@ha[5.3.3.1] / @kerodon[01CE] / @stacks[09PF])
   with LCF-certified tactics `by cas_bar_tor` and `by cas_hochschild`, separating
   group-ring torsion $\mathrm{Tor}_1^{\mathbb{Z}[C_2]}(\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$
   and vanishing étale Hochschild homology $HH_n(R \times R) = 0$ from periodic
   singular $HH_k(\mathbb{F}_2[x]/(x^2)) \cong \mathbb{F}_2^2$,
   $HH_k(\mathbb{Q}[x]/(x^2)) \cong \mathbb{Q}$, and certified 2-torsion
   $HH_1(\mathbb{Z}[x]/(x^2)) \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$;
10. **Chapter 10** ([Dualizable Objects, Symmetric Monoidal & Dennis Traces, and Projective Modules](#chapter-10))
    formalizes monoidal dualizability, symmetric biduality, categorical trace
    cyclicity $\mathrm{tr}(g \circ f) = \mathrm{tr}(f \circ g)$, the **Dennis /
    Hattori–Stallings trace** into $HH_0(A) = A/[A, A]$ (@ha[4.6.1.7] / @kerodon[01C2] /
    @stacks[0FFP]), and the **equivalence between finitely generated projective
    and dualizable $R$-modules** (@ha[7.2.2.7] / @kerodon[01CJ] / @stacks[0593]),
    paired with the `NC-16b` non-dualizability proof for $\mathbb{Z}/2\mathbb{Z}$
    over $\mathbb{Z}$;
11. **Chapter 11** ([Derivations, Square-Zero Extensions, the Cotangent Complex, and Étale Rigidity](#chapter-11))
    establishes $\mathrm{Der}_A(B, M) \simeq \mathrm{Hom}_{\mathrm{CAlg}_{A//B}}(B, B \oplus M) \simeq \mathrm{Hom}_B(\Omega^1_{B/A}, M)$
    (@ha[7.3.4.14] / @stacks[00RO]), cotangent transitivity & conormal $I^2$-vanishing
    (@ha[7.3.3.5] / @stacks[00S2]), square-zero deformation $\mathrm{Der}_A(B, I)$-torsors
    (@ha[7.4.1.26] / @stacks[08P5]), and **constructive Hensel étale square-zero
    lifting invariance** vs. singular dual-numbers obstruction (@ha[7.5.1.1] /
    @kerodon[01D2] / @stacks[00U0]);
12. **Chapter 12** ([LCF-Certified Symbolic Jacobians, Naive Cotangent Homology, and the Arithmetic HKR Bridge](#chapter-12))
    introduces `by cas_cotangent` (`${ns}.CotangentCert` and `${ns}.DerivationCert`),
    kernel-certifying étale ($H_0 = H_1 = 0$), smooth Laurent ($\Omega^1 \cong R^1, H_1 = 0$),
    and singular dual-numbers ($H_1 \neq 0$ and **$\Omega^1_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}} \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$**
    matching Chapter 9's $HH_1$ 2-torsion!);
13. **Chapter 13** ([Equivariant Homotopy, Semidirect Products, and Group Cohomology](#chapter-13))
    formalizes $\infty$-groups, the Segal pointed-finite-set core
    $\mathrm{Aut}_{\mathcal{F}\mathrm{in}_*}(\langle n \rangle_*) \simeq \Sigma_n$
    (@ha[2.4.2.1] / @symmetry[4.7]), $\mathrm{colim}_{BG} \dashv \mathrm{triv}_G \dashv \lim_{BG}$
    (@ha[6.1.6.3] / @cisinski[7.7]), the equivariant norm map $\mathrm{Nm}_G : M_{hG} \to M^G$
    contrasting Maschke splitting against characteristic-2 Tate survival on
    $\mathbb{F}_2[C_2]$, semidirect products $M \rtimes_\varphi G$, and
    $Z^1(G, M) \simeq \mathrm{Sec}(M \rtimes_\varphi G \twoheadrightarrow G)$
    (@ha[5.2.6.10] / @symmetry[8.2] / @stacks[01Z2]) with $H^1(C_2; \mathbb{F}_2) \cong \mathbb{F}_2 \neq 0$;
14. **Chapter 14** ([LCF-Certified Schreier–Sims and Todd–Coxeter Computational Group Theory](#chapter-14))
    introduces `by cas_group` (`PermGroup.{SchreierCert,MemberCert,DerivedOrderCert}`
    and `CosetEnum.CosetCert`), certifying $\Sigma_3, D_8, Q_8, A_4, \Sigma_4$, and
    Grayson's **icosahedral simple group $A_5 \le \Sigma_5$ of order $60$**
    (@symmetry[6.6]) with commutator perfection **`|[A_5, A_5]| = 60`** and
    presentation $\langle r, s \mid r^2, s^3, (rs)^5 \rangle \cong A_5$;
15. **Chapter 15** ([Morita Equivalence, Matrix Progenerators, and Azumaya Algebras](#chapter-15))
    proves **constructive Morita equivalence $\mathrm{Mod}_R \simeq \mathrm{Mod}_{M_2(R)}$**
    (@ha[4.8.4.1] / @sga[4.IV.4] / @stacks[074D]), scalar center identification
    $Z(M_2(R)) \simeq R$, $HH_0$ trace Morita invariance, and **Azumaya matrix
    sandwich separability** $M_2(R) \otimes_R M_2(R)^{\mathrm{op}} \simeq \mathrm{End}_R(M_2(R))$
    (@stacks[074E]), paired with `NC-19b` center separation $\mathbb{F}_2 \times \mathbb{F}_2 \not\sim_{\mathrm{Morita}} \mathbb{F}_2$;
16. **Chapter 16** ([Grothendieck $K_0$ of Stable and Exact Categories](#chapter-16))
    formalizes universal $K_0$-receptors on exact and stable/triangulated categories
    (@ha[1.2.2.4] / @sga[6.IV.2] / @stacks[0B0F]), proving **Euler–Poincaré
    alternating-sum invariance**, **suspension negation $[X[1]] = -[X]$**, and
    $K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \simeq \mathbb{Z} \oplus \mathbb{Z}$
    with unipotence $([\mathcal{O}(1)] - 1)^2 = 0$;
17. **Chapter 17** ([Synthetic Free Loop Spaces $\mathcal{L}X = X^{S^1}$, Mixed Complexes, and Cyclic Homology (`by cas_cyclic`)](#chapter-17))
    constructs $\mathcal{L}X := (S^1 \to X)$, proves **$\mathcal{L}X \simeq \Sigma_{x:X}(x = x)$**
    (@ha[5.5.3.8] / @symmetry[6.6]) and set-level loop collapse vs. non-trivial
    $\mathcal{L}(S^1)$, formalizes 2-periodic Kassel–Loday mixed complexes and
    Hodge-filtered $HC^-$, and introduces `CyclicAlg.CyclicCert` (`by cas_cyclic`)
    certifying **Goodwillie's characteristic-0 nilpotent invariance
    $HP_*(\mathbb{Q}[x]/(x^2)) \cong HP_*(\mathbb{Q})$** vs. characteristic-2
    survival on $\mathbb{F}_2[x]/(x^2)$;
18. **Chapter 18** ([Abstract Six-Functor Formalisms, Recollement, and Formal Verdier Duality](#chapter-18))
    formalizes closed monoidal six-functor morphisms (@sga[4.XVII.5] / @weil[FK.I.11]),
    proves the **Projection Formula** (@ha[6.1.3.9] / @stacks[0944]), vertical and
    horizontal pasting of **Proper Base Change squares** (@weil[thm_fk111_proper_base_change] /
    @stacks[095T]), **Open–Closed Recollement** ($j_! \dashv j^* \dashv j_*$, @ha[A.8.1]),
    and **universal Verdier shriek–star intertwining** $\mathbb{D}_Y(f_! F) \cong f_* \mathbb{D}_X(F)$
    (@sga[4.XVIII.3] / @weil[FK.II.1] / @stacks[0A9P]);
19. **Chapter 19** ([Supermodular Lattices, Harder–Narasimhan Filtrations, and Bost's Slope Vanishing Inequality](#chapter-19))
    formalizes denominator-free cross-multiplied integer slopes, proves the
    exact-sequence slope seesaw, destabilizing join closure on `DegSupermodLattice1`
    (@rh[Formalism.HarderNarasimhan.Statement] / @stacks[0B4S]), twist shift invariance,
    concavity of the Harder–Narasimhan polygon, and **Bost's Slope Vanishing Theorem**
    $\mu_{\min}(L) > \mu_{\max}(M) + \Delta \implies \varphi = 0$
    (@rh[Formalism.HarderNarasimhan.SlopeIneq]), separating HN-unstable
    $\mathcal{O}(1) \oplus \mathcal{O}(-1)$ from semistable $\mathcal{O}(0) \oplus \mathcal{O}(0)$
    despite identical $K_0(\mathbb{P}^1)$ class;
20. **Chapter 20** ([Fock–Gram Positivity, Finite Heisenberg–Weil Representations, Discrete Poisson Summation, and Categorical Rallis Seesaw Duality (`by cas_theta`)](#chapter-20))
    proves weighted Fock–Gram self-positivity and division-free Lagrange Cauchy–Schwarz
    (@rh[Formalism.FockGram.StatementFock]), finite Heisenberg–Weil metaplectic
    commutation and discrete Poisson summation (@weil[FK.I.12] / @ha[5.2.1.3]),
    **inductive $m$-step Rallis seesaw folding** $\langle \Theta^{(m)} f_0, g_m\rangle = \langle f_0, \Theta^{(m)\dagger} g_m\rangle$
    (@rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug]), and `ThetaAlg.ThetaSeesawCert`
    (`by cas_theta`) certifying cyclotomic Poisson summation, quadratic Gauss norms
    $\lvert G(\chi_p)\rvert^2 = p$, PSD Fock–Gram matrices, and seesaw pairings across $p = 3, 5, 7$;
21. **Chapter 21** ([Constructive Smith Normal Form (`by cas_smith`), DVR Cokernel Lengths, and Arakelov Quotient Slope Bounds](#chapter-21))
    proves unimodular Smith equivalence $U A V = \operatorname{diag}(d_1,\dots,d_r)$
    ($d_1 \mid \dots \mid d_r$, [Smith 1861](#ref-smith-1861), @stacks[00L0], @ha[7.2.1.19]),
    DVR valuation-length additivity $v(\det A) = \sum_i v(d_i)$ (@rh[Formalism.SmithDeterminants.StatementDVR]),
    **Arakelov quotient/sublattice slope bounds** (@rh[Formalism.SizeWindowBrackets.QuotientSlopeBoundsWith])
    and **`pointwise_ask_le_main_plus_err_of_bost_slope`** ($\mathrm{ASK}(u_0) \le \mathrm{Main}(u_0) + \mathrm{Err}(u_0)$,
    @rh[Formalism.SizeWindowBrackets.SlopesFromSizeAndCount]), paired with `SmithAlg.SmithDvrCert`
    (`by cas_smith`) and `NC-22a` non-Smith $(4,6)$ & zero-gain refutations; and
22. **Chapter 22** ([Finite Fourier–Gauss Duality (`by cas_gauss`), Weighted Genus Theta Independence, and Multi-Scale `GrowthSizeBound`](#chapter-22))
    proves finite-field Gauss operator inversion $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v) = \lvert\mathbb{F}_q\rvert \cdot v$
    on zero-sum vectors and **stabilizer-weighted genus theta-lift independence** across
    arbitrary class transversals (@rh[Formalism.ThetaLiftIndependence.Statement] / @weil[FK.I.12]),
    **4-character translate isolation** of $G_{\mathrm{sig}}$ on $\mathbb{Z}/2\mathbb{Z} \times H$,
    and **`growth_size_bound_of_size_windows`** (@rh[Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis]),
    paired with `SmithAlg.GaussGrowthCert` (`by cas_gauss`) over $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$
    and `NC-22b` invariant-vector & unweighted-genus refutations;
23. **Chapter 23** ([Exact Rationals `ExactRat1`, Bishop Regular Cauchy Reals `CauchyReal1`, Paired Dirichlet $\eta(s)$, and the Arithmetic von Mangoldt Ramp](#chapter-23))
    constructs `ExactRat1`, Bishop regular `CauchyReal1` ([Bishop 1967](#ref-bishop-1967))
    with **`0`-`LEM` tightness `real_eq_of_not_lt_and_not_gt`** (@rh[CharacterBoxes.ClaimStrip]),
    **constructive rational abscissa separation `extract_rational_abscissa_separator`**
    (@rh[CharacterBoxes.ZeroFreeAllOfTopG]), convergent paired alternating Dirichlet $\eta(s)$
    (`IsNontrivialZetaZero`, `eta_real_strip_pos`), and trial-division prime-power `arithRampRat`;
24. **Chapter 24** ([Unconditional Odd-Prime Binomial Lifting-the-Exponent, General Finite-Group Gauss Inversion, and Rational `GrowthSizeBound`](#chapter-24))
    proves **unconditional odd-prime Lifting-the-Exponent `lte_unit_int_odd_prime`** from
    $p \mid \binom{p}{k}$ ($1 \le k < p$, @rh[Formalism.ResultantValuation.WindowValuation]),
    **general finite-group Gauss operator inversion `gaussOp_dual_comp_general_finite_group`**
    over arbitrary $\mathbb{F}_q^\times$ (@rh[Formalism.ThetaLiftIndependence.Statement] / @weil[FK.I.12]),
    and **rational `GrowthSizeBound` with additive error `rational_growth_size_bound_with_additive_err`**,
    paired with `NC-23b` $p=2$ LTE and $\mathbb{F}_5^\times$ non-zero-sum counterexamples;
25. **Chapter 25** ([Centered Arithmetic Prime Remainder $R_{d,q}(x)$, Refining Rational Logarithms, Mertens's Upper Bound, and the Two-Scale `OneSidedBound` Reduction](#chapter-25))
    constructs Sernau's centered remainder `primeRemainderReal` ([Sernau 2026](#ref-sernau-grh)),
    proves **Mertens's upper bound `sum_vonMangoldt_div_le`**, symbolic $18480 = 2 \cdot 9240$
    half-period parity **`dvd_two_mul_succ_and_not_dvd_succ`**, $\frac{26}{y}$ floor interpolation
    **`primeRemainder_sub_primeRemainder_floor_le`**, and **`eventually_primeRemainder_le_rpow`**
    feeding **`LFunction_ne_zero_of_primeRemainder_le`**, paired with `NC-24b` uncentered $\Omega(y)$ refutations;
26. **Chapter 26** ([Exact Rational Product Formula, Choice-Free Norm-Witness `HeightLe`, `TwistedLattice1`, and Sernau's `star_inequality`](#chapter-26))
    proves the exact rational **`log_product_formula`** over $\mathbb{Q}^\times$, Steinitz-free
    norm-witness **`HeightLe_nonneg_of_one`**, **`covolume_add_index_nonneg`**, **`integral_forms_long`**,
    and Sernau's **`star_inequality`** ($D.m \cdot D.\mathrm{totalRemainder} \le_{\mathbb{Q}} D.f \cdot D.a \cdot D.\mathrm{logB}^5$),
    paired with `NC-24b` omitted-prime and zero-rank-share refutations;
27. **Chapter 27** ([Generalized Residue-Class Prime Remainders, `PrimeSums` Seam Closure, Hilbert–Schmidt Dispersion + Wolsey Greedy Covering, and `LongForms` Basis Completion](#chapter-27))
    generalizes **`eventually_primeRemainder_le_rpow`** across arbitrary $(d, q_0)$ (`dvd_two_mul_succ_and_not_dvd_succ_of_cong`, closing Seam #1),
    proves `0 < Re(s)` imprimitive Euler-factor non-vanishing **`imprimitive_euler_nonvanishing_right_of_imag_axis`** vs. $\operatorname{Re}(s) = 0$ vanishing (`NC-25c`)
    and exact Chowla–Selberg sign **`c1_chowla_selberg_sign_relation`**, proves `PrimeSums` double-sum cancellation **`totalRemainder_eq_primeRemainder_diff`**
    and external **`oneSidedPrimeData_of_star_and_gaussFiltration`** (closing Seam #2), and establishes Hilbert–Schmidt dispersion + Wolsey submodular greedy
    **`enough_forms_of_hs_dispersion`** ([Wolsey 1982](#ref-wolsey-1982)) and **`long_forms_height_closure`**; and
28. **Chapter 28** ([Spherical Behrend 3-Term-Free Sparsity, `ColengthDvd` DVR/SNF Calculus, and Glued-NbE Controlled Unfolding (`@[simpl_nomatch]` & `#probe`)](#chapter-28))
    proves **Behrend spherical 3-term-free sparsity** (`exists_sphere_slice_pigeonhole`, `exists_spherical_behrend_three_term_free`, `sparse_bPlaces_of_lte_order`, [Behrend 1946](#ref-behrend-1946)),
    choice-free **`ColengthDvd`** and DVR Smith cokernel bound **`dvr_colength_le_val_of_smith`**, and Wave 18A Glued-NbE / `@[simpl_nomatch]` / `#probe` controlled unfolding (`NC-25a` & `NC-25b`).

Copyright © 2026 the emdash and endash contributors. Licensed under
[CC BY-SA 3.0](#book-license). [Appendix A](#appendix-evidence) records the checked statements
and the exactness question from the chapter on stability. The 49 items in
`books/catalogs/lurie-ha-map.json` specify their own formal scope.
Book compilation links claims to declarations, checks their axiom
reports and verifies the live examples. Bibliographic correspondence
can extend beyond a checked statement.
