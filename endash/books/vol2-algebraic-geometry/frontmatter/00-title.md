<a id="edition-notice"></a>

## Volume II — `endash` Synthetic & Computational Algebraic Geometry (`0.8.0-endash`)

**Foundations review, 29 December 2026.** The edition number
identifies the original volume. The formal claims in this text
are relative to their displayed inputs. In particular, a
certificate for a matrix or a prime-field curve covers that
instance. A theorem with literature or bridge arguments remains
conditional on witnesses for those arguments.

This monograph is **Volume II** of the machine-checked `endash` series, building
directly on **Volume 0** (*Functorial Type Theory: Univalent Foundations for
Mathematics*, `1.3.0-endash`, @vol0[edition-notice]) and **Volume I** (*Synthetic
& Computational Higher Algebra*, `1.1.0-endash`, @vol1[edition-notice]). Where
Volume 0 established Grothendieck sites, the `0`-axiom `Sheafify` reflector
(@vol0[chapter-20]), Zariski localizations and projective gluing (@vol0[chapter-21],
@vol0[chapter-23]), `AbelianCat` homological algebra (@vol0[chapter-31]), and
constructive finite combinatorics & univalent symmetry (@vol0[chapter-33]), and
where Volume I established commutative algebras and relative tensor products
(@vol1[chapter-8]), dualizable $\leftrightarrow$ finitely generated projective
modules (@vol1[chapter-10]), Kähler differentials $\Omega^1_{B/A}$ and Hensel
étale lifting (@vol1[chapter-11], @vol1[chapter-12]), principal torsor
cohomology (@vol1[chapter-13]), Harder–Narasimhan slope vanishing (@vol1[chapter-19]),
and Fock–Gram / Rallis seesaw duality (@vol1[chapter-20]), Volume II develops a
choice-free, computational synthesis of Grothendieck–Dieudonné *Éléments de
Géométrie Algébrique* ([Grothendieck–Dieudonné 1960–1967](#ref-ega)), *Séminaire
de Géométrie Algébrique* ([Grothendieck SGA 1–7](#ref-sga)), *The Stacks Project*
([Stacks](#ref-stacks)), Hartshorne ([Hartshorne 1977](#ref-hartshorne)),
Cherubini et al. ([Cherubini et al. 2025](#ref-cherubini-synthetic)), and
Weil–Stepanov finite-field arithmetic geometry ([Weil 1949](#ref-weil-1949);
[Freitag–Kiehl 1988](#ref-freitag-kiehl); [Stepanov 1969](#ref-stepanov-1969))
across all **ten** validated literature coordinates (`@rh`, `@weil`, `@sga`,
`@ega`, `@stacks`, `@ha`, `@kerodon`, `@cisinski`, `@mathlib`, `@symmetry`):

1. **Chapter 1** ([Functor of Points, Zariski Sieve Classifiers, and Quasi-Coherent Descent](#chapter-1))
   reconciles Yoneda functor-of-points $\mathrm{Spec}(A)(R) := \mathrm{Hom}_{\mathrm{CAlg}}(A, R)$
   (@ega[I.1.1] / @stacks[01I7] / @mathlib[AlgebraicGeometry.Scheme]) with Volume 0's
   Zariski principal sieves $D_U(f) : \mathrm{Sheaf.Sieve}$ (@ega[I.1.3] / @stacks[00E0]),
   proves localization representability $\mathrm{Spec}(A_f)(R) \simeq D(f)(R)$,
   establishes $\mathrm{QCoh}(\mathrm{Spec}\,A) \simeq \mathrm{Mod}_A$ (@ega[I.1.4] /
   @stacks[01I9]) and base change $f^* \dashv f_*$ (@ega[I.1.5] / @stacks[01AG]),
   and constructs chart-glued $\mathrm{QCoh}(\mathbb{P}^1_R)$ via Laurent cocycle
   descent (@ega[I.2.5] / @stacks[0238]), paired with `NC-18a` refutations of
   $D(0)(R)$ and non-cocycle $\mathrm{GL}_2(\mathbb{F}_2)$ gluing;
2. **Chapter 2** ([Vector Bundles, Principal Torsors, Cartier Divisors, and $\mathrm{Pic}(\mathbb{P}^1) \simeq \mathbb{Z}$](#chapter-2))
   bridges affine vector bundles, dualizable modules, finitely generated
   projective modules (@ega[I.9.4] / @stacks[0B8N] / @ha[7.2.2.7]), and principal
   $\mathrm{GL}_r$-frame torsors (@ega[I.9.5] / @stacks[049A] / @symmetry[7.4]),
   formalizes effective Cartier divisors $(\mathcal{L}, s)$ with regular sections
   (@ega[IV.21.1] / @stacks[01WR]), proves $\mathcal{O}(n) \otimes \mathcal{O}(m) \simeq \mathcal{O}(n+m)$,
   $\mathcal{O}(n)^\vee \simeq \mathcal{O}(-n)$, and $\Gamma(\mathbb{P}^1_R, \mathcal{O}(1)) \simeq R^2$
   (@ega[II.2.5] / @stacks[01X0]), and proves the constructive Picard group
   isomorphism **$\mathrm{deg} : \mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} (\mathbb{Z}, +)$**
   (@ega[II.4.2] / @stacks[0BXJ]);
3. **Chapter 3** ([The Euler Exact Sequence, Canonical Bundle $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$, Riemann–Roch, and Serre Duality](#chapter-3))
   proves the Leibniz unit-inversion law $d(t^{-1}) = -t^{-2}\,dt$ on Volume I's
   derivations to glue Kähler differentials into $\omega_{\mathbb{P}^1/R} := \Omega^1_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$
   (@ega[IV.16.4] / @stacks[01V4]), proves exactness and global non-splitting of
   the **Euler short exact sequence** $0 \to \Omega^1_{\mathbb{P}^1/R} \to \mathcal{O}(-1)^{\oplus 2} \to \mathcal{O}_{\mathbb{P}^1} \to 0$
   with $\Lambda^2(\mathcal{O}(-1)^{\oplus 2}) \simeq \omega_{\mathbb{P}^1/R}$
   (@ega[IV.16.5] / @stacks[0FMI]), computes all-integer Čech cohomology to prove
   genus-0 **Riemann–Roch** $\chi(\mathbb{P}^1, \mathcal{O}(n)) = n + 1$
   (@ega[III.2.1] / @stacks[01XS]), and establishes the coboundary-invariant
   residue trace $\mathrm{res} : H^1(\mathbb{P}^1_R, \mathcal{O}(-2)) \xrightarrow{\sim} R$
   and **non-degenerate algebraic Serre duality**
   $H^1(\mathbb{P}^1_R, \mathcal{O}(m)) \simeq \mathrm{Hom}_R(H^0(\mathbb{P}^1_R, \mathcal{O}(-m-2)), R)$
   (@ega[III.2.2] / @stacks[0B59]);
4. **Chapter 4** ([Graded $\mathrm{Proj}\,S_\bullet$, LCF Gröbner Hilbert–Serre Polynomials (`by cas_hilbert`), and Blowups](#chapter-4))
   introduces `by cas_hilbert` (`GradedAlg.HilbertCert`), verifying homogeneous
   Gröbner bases ($D_L G = L F$, $D_B F = B G$, Buchberger S-pair reductions),
   Macaulay inclusion-exclusion $HF_{S/I}(d)$, and **Hilbert–Serre binomial
   polynomials $HP_{S/I}(d)$** inside `src/check.ts` (@ega[II.2.6] / @stacks[00JV])—certifying
   $\mathbb{P}^2$, smooth conics ($\deg = 2, p_a = 0$), **smooth elliptic plane
   cubics** ($\deg = 3, p_a = 1$), the **twisted cubic in $\mathbb{P}^3$**
   ($\deg = 3, p_a = 0$, @ega[III.5.2] / @stacks[0B9T]), Bézout intersections,
   and the **Rees blowup $\mathrm{Bl}_{(0,0)}\mathbb{A}^2$** ideal $\langle x_0 u_1 - x_1 u_0 \rangle$
   ($HP(d) = (d+1)^2$, @ega[II.8.1] / @stacks[01OF]);
5. **Chapter 5** ([Finite-Field Projective Point Counting, the Fano Plane, and Hasse–Weil Zeta Rationality](#chapter-5))
   formalizes constructive cellular point-counting $\lvert\mathbb{P}^n(\mathbb{F}_q)\rvert = \sum_{i=0}^n q^i$
   (@ega[II.2.4] / @stacks[01J6] / @symmetry[2.24]), certifying $\lvert\mathbb{P}^1(\mathbb{F}_2)\rvert = 3$,
   the **7-point Fano plane $\mathbb{P}^2(\mathbb{F}_2) \simeq \mathrm{Fin}\,7$**,
   $\lvert\mathbb{P}^3(\mathbb{F}_2)\rvert = 15$, and smooth conics
   $\lvert C(\mathbb{F}_q)\rvert = q + 1$, and proves **Hasse–Weil Zeta power-series
   rationality** $(1 - t)(1 - qt)Z_{\mathbb{P}^1/\mathbb{F}_q}(t) = 1$ together
   with the **Riemann–Roch functional equation**
   $Z_{\mathbb{P}^1/\mathbb{F}_q}(1/(qt)) = q t^2 Z_{\mathbb{P}^1/\mathbb{F}_q}(t)$
   (@ega[III.2.4] / @stacks[020M]);
6. **Chapter 6** ([Synthetic Tangent Bundles $TX = X^{\mathbb{D}}$, Vector-Field Lie Algebras, and the Infinitesimal Étale Modality](#chapter-6))
   constructs the formal disk $\mathbb{D}(R) := \mathrm{Spec}(R[\varepsilon]/(\varepsilon^2))$
   and synthetic tangent bundle $TX(R) := X(R[\varepsilon]/(\varepsilon^2))$
   (@sga[1.I.4] / @ega[IV.16.5] / @stacks[0B2C]), proves $T(\mathrm{Spec}_A B) \simeq \mathbb{V}(\Omega^1_{B/A})$,
   proves the **Lie bracket Jacobi identity** on derivations (@mathlib[RingTheory.Derivation.Lie]),
   establishes $\mathbb{D}$-orthogonal étale lifting (@ega[IV.17.1] / @stacks[00UQ]),
   and identifies **$T(\mathbb{P}^1_R) \simeq \mathcal{O}(2)$** with $\Gamma(\mathbb{P}^1_R, T\mathbb{P}^1) \simeq R^3$;
7. **Chapter 7** ([Constructive Cayley–Hamilton / Nakayama, Flat Modules, and Faithfully Flat `fppf` Descent](#chapter-7))
   proves the choice-free **determinant-trick Nakayama lemma** (@ega[I.0.7] / @stacks[00DV]),
   projective flatness & regular-element torsion-freeness (@ega[0.6.1] / @stacks[00H9]),
   and **faithfully flat (`fppf`) Amitsur cosimplicial descent** via Barr–Beck
   (@sga[1.VIII.1] / @stacks[023M] / @ha[4.7.3.5]), paired with [Appendix B](#appendix-b)
   documenting the `0`-axiom Classical Prime-Stalk Dictionary ($\iota_{\mathfrak{p}} \in D(f)(A_{\mathfrak{p}}) \iff f \notin \mathfrak{p}$);
8. **Chapter 8** ([Azumaya Algebras, Matrix Progenerators, and Brauer Triviality on Schemes](#chapter-8))
   interprets @vol1[chapter-15]'s matrix progenerators geometrically (@sga[4.IV.4] /
   @stacks[074D], @stacks[074E]), proving $[M_2(R)] = 1 \in \mathrm{Br}(\mathrm{Spec}\,R)$
   via $M_2(R) \otimes_R M_2(R)^{\mathrm{op}} \simeq \mathrm{End}_R(M_2(R))$ while
   refuting Morita equivalence across disconnected étale covers;
9. **Chapter 9** ([Grothendieck $K_0(\mathbb{P}^1_R) \cong \mathbb{Z} \oplus \mathbb{Z}$, Projective Bundle Decomposition, and the First Chern Character](#chapter-9))
   proves $(\mathrm{rk}, c_1) : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} \mathbb{Z} \oplus \mathbb{Z} \cong \mathbb{Z}[\tau]/(\tau^2)$
   (@sga[6.IV.2] / @stacks[0B0F] / @ha[1.2.2.4]) with $([\mathcal{O}(1)] - [\mathcal{O}(0)])^2 = 0$;
10. **Chapter 10** ([Algebraic de Rham Cohomology, the Characteristic-$p$ Cartier Isomorphism, and Connes–HKR `by cas_derham`](#chapter-10))
    proves characteristic-free wedge antisymmetry, $d_{\mathrm{dR}}^2 = 0$, and
    Connes–HKR $(b, B)$-intertwining (@ha[5.3.3.2] / @kerodon[01CE]), paired with
    `DeRhamAlg.DeRhamCert` (`by cas_derham`, @sga[7.II.1] / @stacks[0FKL]) certifying
    $\mathbb{A}^2_{\mathbb{Q}}$, punctured $\mathbb{G}_{m,\mathbb{Q}}$ residue
    $[\frac{dt}{t}]$, **char-2 Cartier survival on $\mathbb{F}_2[x]$**, and
    singular cusp $y^2 = x^3$ Kähler jumps;
11. **Chapter 11** ([Sheaf Recollement, Nisnevich / Zariski Excision, and Poincaré Duality](#chapter-11))
    realizes @vol1[chapter-18]'s six-functor formalism on the 2-point Sierpiński
    trait $0 \to j_! j^* \mathcal{F} \to \mathcal{F} \to i_* i^* \mathcal{F} \to 0$
    (@sga[4.IV.9.5] / @weil[FK.I.8] / @stacks[0F4X]), proves Mayer–Vietoris
    Nisnevich/Zariski excision (@stacks[0AH5]), and derives Poincaré curve Betti
    symmetry while refuting naive non-proper base change (@weil[thm_fk111_proper_base_change]);
12. **Chapter 12** ([Special $\lambda$-Rings, Adams Operations $\psi^k$, and Grothendieck–Riemann–Roch](#chapter-12))
    equips $K_0^{\mathrm{glued}}(\mathbb{P}^1_R)$ with division-free exterior
    $\lambda^2$ and **Adams operations $\psi^k([\mathcal{O}(n)]) = [\mathcal{O}(kn)]$**
    (@sga[6.V.2] / @sga[6.V.4] / @stacks[02U0]), constructs $A^*(\mathbb{P}^1) = \mathbb{Z}[h]/(h^2)$
    and integral $\mathrm{td}(T_{\mathbb{P}^1}) = 1 + h$, and proves **Functorial
    Grothendieck–Riemann–Roch** $\mathrm{ch}(p_!(e)) = p_*(\mathrm{ch}(e)\cdot\mathrm{td}(T_{\mathbb{P}^1})) = \chi(\mathbb{P}^1_R, e)$
    (@sga[6.VIII.3] / @ega[III.2.5]);
13. **Chapter 13** ([Joyal $\delta$-Rings, Truncated Witt Vectors $W_2(R)$, and Étale Kummer / Artin–Schreier Torsors](#chapter-13))
    formalizes 2-typical Joyal $\delta$-rings ([Bhatt–Scholze 2022](#ref-bhatt-scholze)),
    length-2 Witt vectors $W_2(R)$ with **$W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$**
    (@sga[4.5.Cycle.2] / @stacks[01Z0]), and Artin–Schreier ($x^2 - x$) / Kummer
    ($u^n$) étale torsor kernels (@weil[lem_fk101_etale_iff_fibres_finite_separable] / @stacks[03PK]);
14. **Chapter 14** ([The Grothendieck–Lefschetz Trace Formula and Certified Elliptic Hasse–Weil Bounds (`by cas_lefschetz`)](#chapter-14))
    proves **Graded Lefschetz Supertrace Conservation** and the **Poincaré
    reciprocal functional equation** (@sga[5.III.4] / @weil[FK.III.3] / @stacks[03SL]),
    paired with `WeilAlg.WeilTraceCert` (`by cas_lefschetz`, @weil[thm_fk404_deligne_weil_conjecture])
    certifying exact Frobenius polynomials $P_1(t) = 1 - a_p t + p t^2$, Newton–Lefschetz
    recurrence, and **Lagrange 4-square Hasse–Weil bounds $4p - a_p^2 = \sum_{j=0}^3 s_j^2 \ge 0$**
    across smooth elliptic curves over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$;
15. **Chapter 15** ([Higher Infinitesimal Thick-Disks $\mathbb{D}_m$, Characteristic-Free Hasse–Schmidt Derivatives, and Discrete Valuations](#chapter-15))
    constructs second-order jet rings $J_2(R) = R[\varepsilon]/(\varepsilon^3)$ and
    thick-disks $\mathbb{D}_2(R) = \{d \mid d^3 = 0\}$ (@ega[IV.16.8] / @sga[7.XVII.2]),
    proves the synthetic Taylor bridge $p(a + \varepsilon) = (p(a), (\mathcal{D}^{(1)}p(a), \mathcal{D}^{(2)}p(a)))$,
    proves **Vandermonde iteration** $\mathcal{D}^{(i)}\mathcal{D}^{(j)} = \binom{i+j}{i}\mathcal{D}^{(i+j)}$
    and **exact characteristic-free multiplicity** $(x-a)^m \mid p(x) \iff \forall k < m,\;\mathcal{D}^{(k)}p(a) = 0$
    (@stacks[09CH] / @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]),
    and formalizes `DiscreteValuation1` (@stacks[00I8]), contrasting Hasse $\mathcal{D}^{(2)}((x-1)^2)(1) = 1$
    against char-2 factorial collapse (`NC-21a`);
16. **Chapter 16** ([Stepanov Multiplicity (`by cas_stepanov`), Weil Correspondence Positivity, and the Modular Iterated-Theta–Slope Zero-Free Architecture](#chapter-16))
    proves the **Stepanov–Bombieri Multiplicity Bound** $m \cdot N \le \deg P$ and
    Castelnuovo–Severi / Weil $2 \times 2$ Gram correspondence bound $\lvert a_q\rvert^2 \le 4 g^2 q$,
    introduces `ThetaAlg.StepanovCert` (`by cas_stepanov`) certifying explicit Stepanov
    auxiliary polynomials over $\mathbb{F}_3, \mathbb{F}_5$ (`mult = 2` & `3`), $\mathbb{F}_7, \mathbb{F}_{11}$,
    and proves **`critical_strip_reflection_iff`** (@rh[CharacterBoxes.ClaimStrip]) and
    **`modular_rh_from_seesaw_slope_package`** (@rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug] /
    @rh[CharacterBoxes.MainConclusion]) with **`0` axioms**;
17. **Chapter 17** ([Block Laplace Determinants, Sylvester Resultants (`by cas_resultant`), Odd-Prime Lifting-the-Exponent, Interlaced Vandermonde Bounds, and Consecutive-Run Multiplicity](#chapter-17))
    proves $2 + 2$ **block Laplace determinant expansion** (@rh[Formalism.ResultantValuation.ResultantConjugate] /
    @stacks[00L1]), Bézout resultant valuation bounds $\min(v(f(\alpha)), v(g(\alpha))) \le v(\operatorname{Res}(f,g))$,
    **odd-prime Lifting-the-Exponent** $v_p(u^i - 1) = 1 + v_p(i)$ (@rh[Formalism.ResultantValuation.WindowValuation]),
    **interlaced Vandermonde inequalities** (@rh[Formalism.LogVandermondeBounds.VandPlace]), and
    **`valuation_multiplicity_of_consecutive_run`** (@rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]),
    paired with `SmithAlg.ResultantLteCert` (`by cas_resultant`) and `NC-22b` failure of naive LTE at $p = 2$; and
18. **Chapter 18** ([Choice-Free Dyadic Page Selection (`exists_dyadic_pageN`), Window Intersection (`topDesWin`), and the Five-Engine RH Spine](#chapter-18))
    proves choice-free constructive dyadic page selection $2^e \in [X, 2X)$ (`exists_dyadic_pageN`,
    @rh[CharacterBoxes.ExistsPageN], **`0` `Classical.choice`**!), monotone `Sha`-window restriction
    (`vvle_mono`, @rh[CharacterBoxes.DesWin]), closed-family window intersection (`topDesWin_connected`,
    @rh[ThetaPairLifts.ThirdPlaceSeries.TopShape]), and single-scale synthesis `engines_1_to_3_growth_bound_at_scale`
    from @vol1[chapter-20]–@vol1[chapter-22];
19. **Chapter 19** ([Positive Constructive Landau Window Criterion (`zeroFree_of_rpow_window`) and Cofinal `VWin` Dyadic Page Sub-Windows](#chapter-19))
    formalizes positive Mellin window zero-freeness **`zeroFree_of_rpow_window`** (@rh[CharacterBoxes.ZeroFreeAllOfTopG])
    on @vol1[chapter-23]'s `Complex1 := CauchyReal1 × CauchyReal1` and cofinal `VWin` sub-window
    intersection **`vwin_dyadic_page_subwindow`** (@rh[CharacterBoxes.ExistsPageN], @stacks[09CK])
    consuming `exists_dyadic_pageN` across all $y \in [Y, Y^2]$, paired with `NC-23a` oscillating-ramp
    refutation `single_point_bound_cannot_discharge_window_criterion`;
20. **Chapter 20** ([Non-Bypassed `ValMult` + Resultant/Vandermonde/Smith Slope Shifts and the Constructive Critical-Strip Zeta Spine](#chapter-20))
    proves **`valmult_consecutive_run_smith_slope_shift`** (@stacks[0B4T]) directly joining
    @vol1[chapter-24]'s `lte_unit_int_odd_prime`, `vandN_rowPar_lower_bound`, `resultant_bezout_common_eval_dvd`,
    and `smith_det_valuation_eq_coker_length`, splits pre-2026 classical theorems
    (`Pre2026ClassicalLiteratureAssumptions`) from post-classical 2026 instantiation glue
    (`Alpoge2026BridgeInstantiateAssumptions`), and proves **`conditional_cauchy_strip_zeta_rh_from_literature_and_bridge`**
    (@rh[CharacterBoxes.MainConclusion]);
21. **Chapter 21** ([Universal Distinct-Root Hasse Multiplicity and Universal Odd-$\mathbb{F}_q$ Weierstrass Stepanov Curves](#chapter-21))
    proves **`universal_hasse_distinct_roots_multiplicity_bound`** ($m \lvert S\rvert \le \deg f$, @stacks[09CH])
    and **`universal_odd_char_weierstrass_stepanov_bound`** over **every** odd finite field $\mathbb{F}_q$
    ($q = 2r + 1 \ge 3$) and Weierstrass cubic $y^2 = x^3 + ax + b$ (@stacks[03W2]), plus
    `quadratic_twist_point_sum_over_fq` and `NC-23b` $\mathbb{Z}/4\mathbb{Z}$ & $\mathbb{F}_9$ counterexamples,
    and `NC-23b` $\mathbb{Z}/4\mathbb{Z}$ & $\mathbb{F}_9$ counterexamples;
22. **Chapter 22** ([Constructive Correlation: Sernau's Local-Ring `stepanov_count`, Multivariate `gaussFiltration`, and Extreme-Term Defect Shift (`RootLemma`)](#chapter-22))
    ports Sernau's `RootLemma` ([Sernau 2026](#ref-sernau-grh), @rh[UpperBound.ElementaryDivisors.RootLemma], @stacks[09CL])
    with **`0` `Classical.choice` and `0` `LEM`**, proving **`stepanov_count`** ($E \cdot \lvert k_W\rvert \le \deg\Phi$,
    certified sharp on $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{F}_2$), `ExactRat1` **`gaussFiltration`**,
    **`defect_nonpos_of_extreme_term`**, and **`mem_gaussFiltration_sub_defect_div_three`**;
23. **Chapter 23** ([Re-Wired Dirichlet GRH Constructive Spine, De-Bypassed Slope Transport, and Automated Anti-Goodhart Semantic Ablation Gates](#chapter-23))
    unifies @vol1[chapter-23]–@vol1[chapter-26] and Chapter 22 into **`sernau_dirichlet_grh_spine_from_literature_and_star_bridge`**
    (explicitly scoped to **Dirichlet GRH**, @stacks[0B4U], @rh[Main.DirichletGRHSpine]) with **`0` `DISCARDED_PROOF_ARGUMENT`**
    findings, programmatic semantic ablation checks (`runSemanticAblationCheck`), and exact `snap.env.globals` symbol hygiene;
24. **Chapter 24** ([Constructive Specialization: Weierstrass Discriminant Bézout, Kummer Biquadratic Coprimality, and the Sharp Genus-1 Hasse Curve RH Bound ($t^2 \le 4q$)](#chapter-24))
    proves universal `CommRing1` **`discriminant_bezout_identity`** and **`kummer_B2_coprimality_identity`**, and derives
    by $\mathbb{Z}$-induction from the `Nat` parallelogram law on `NonsingularOddFqEllipticKummer1` the **sharp genus-1 Hasse
    bound `sharp_genus1_hasse_trace_sq_le_four_q`** ($t^2 \le 4q$, [Hasse 1936](#ref-hasse-1936), @stacks[03W2], @stacks[03W4]);
25. **Chapter 25** ([Short Sign-Only Proof of Deligne's Arbitrary-Dimension Frobenius Eigenvalue Bound (Weil I & II Modulo Pre-1993 Étale & Weak Lefschetz)](#chapter-25))
    proves positive-multiplicity **`endomorphism_power_sum_eigenvalue_bound`** (without invertibility on $K_k$), all-characteristic
    tridiagonal character unitarity **`bilinear_character_kernel_unitary`** & **`tridiagonal_path_character_sum_sq_bound`** (including $\operatorname{char} E = 2$),
    Gysin + $(-1)$ Tate-twist **`gysin_weak_lefschetz_remainder_trace_positivity`**, and **`deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`**
    ([Deligne 1974/1980](#ref-deligne-weil); [Katz 1993](#ref-katz-1993); [Sign-Only Deligne Preprint 2026](#ref-deligne-sign-only-2026); @stacks[00OY]; @stacks[03W5])
    modulo **only** pre-1993 `Pre1993EtaleAndWeakLefschetzAssumptions` (`classical-literature-boundary`); and
26. **Chapter 26** ([De-Seamed Dirichlet GRH Constructive Spine, Constructively Inhabited `SernauDirichletGRHBridge1` Toy Model, and Complete Lean 4 Concordance](#chapter-26))
    eliminates `transportPrimeClassBound` (Seam #1), `oneSidedDataFromStarAndFiltration` (Seam #2), and constant-motive `Eq.rec` shims (Seam #3),
    wires @vol1[chapter-27]–@vol1[chapter-28]'s **`oneSidedPrimeData_of_star_and_gaussFiltration`** and generalized **`eventually_primeRemainder_le_rpow`**,
    and proves **`sernau_bridge_toy_model_inhabited`** (@stacks[0B4V], @rh[Main.DirichletGRHSpine]), culminating in **[Appendix C](#appendix-c)**.

1. **Metadata**
   - **Title**: *Synthetic & Computational Algebraic Geometry*
   - **Volume**: Volume II of *Functorial Type Theory, Synthetic Higher Algebra, & Algebraic Geometry*
   - **Version**: `0.8.0-endash`
   - **Kernel**: `endash-direct-nbe-v1`. See @vol0[appendix-formal-presentation] for the current rules.

Copyright © 2026 the emdash and endash contributors. Licensed under
[CC BY-SA 3.0](#book-license). [Appendix A](#appendix-evidence) gives the statement associated
with each checked entry. The 55 items in
`books/catalogs/stacks-ega-map.json` specify their own formal scope.
The 39 items in `books/catalogs/rh-spine-map.json` include six
literature or bridge boundaries. Their appearance in the catalog
does not establish the corresponding hypotheses. Book compilation
checks the register, the references and the live examples.
