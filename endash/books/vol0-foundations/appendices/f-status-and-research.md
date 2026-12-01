<a id="appendix-status"></a>

# Appendix F. Implementation Status And Research Directions

This appendix summarizes the verified scope of **Volume 0** (`1.2.0-endash`,
Chapters 1–32, **`190 / 199` `checked` claims, `0` `formal-consequence` remaining**)
over `endash`'s direct `Q`-free NbE kernel, separating `0`-axiom checked
mathematics from open research boundaries and from the higher-algebra
developments of **Volume I**.

## F.1 Volume 0 Status Matrix

| Area | Checked `0`-axiom nucleus in `endash` (Volume 0) | Explicit open boundary |
| --- | --- | --- |
| Equality-local & classical types | `Empty`, `Unit`, `Bool`, `Nat`, `Int`, `Option`, `Sum`, `Fin`, `Subtype`, Lean 4 `Init.Data.List` (`166` decls), `J`, `funext`, Hedberg sethood | General user-defined coinductive types and impredicative `Prop` erasure |
| Directed categories & dualities | `StrictCat(u)`, `GrayCat(u)`, iterated `Hom`, bitstream dualities `{ diff, tail }` (`op`, `co`, `coAbove2`, `totalOp`), bunched `,` / `;` contexts, raw product-projection cut (`cut_product_projection_fst_eq`) | Complete weak $(\infty, \omega)$ coherence metatheory |
| Directed families & dependent homs | $\mathsf{Cat}_{\mathrm{cart}}$ families, 2-periodic `Sigma(±)`, `Pi` sections, direct `Q`-free `homd` & mixed-variance `homdc`, Grothendieck $\int_{\mathcal{C}} P$, Cartesian/coCartesian lifts, straightening–unstraightening, & dependent Beck–Chevalley | Unrestricted exchange across `;` dependency edges (intentionally forbidden by soundness control `NC-1..5`) |
| `WalkingEnd` & `ListCat` bridge | `WalkingEnd.homEquivNat`, `loop_not_isIso`, `power_add`, `encode_comp`, `WalkingEnd.homEquivListUnit`, `toListUnit_comp`, `List.sigmaTupleEquiv` | Full higher-categorical initiality over arbitrary weak $\omega$-algebras |
| Univalence, Yoneda, Karoubi, & SIP | Groupoid `ua`, `BZ2` strict-vs-univalent (`NC-12a`), `idToIso1`, Karoubi envelope $\mathrm{Idem}(\mathcal{C})$ (`KaroubiCat1`, `karoubi_idempotent_splits`), Twisted Arrow $\mathrm{Tw}(\mathcal{C})$, full Yoneda Lemma, Fundamental Theorem (`FF + SplitEssSurj -> CatEquiv`), SIP Thm. 15.3, & Rezk | Native $(\infty, \omega)$ structure identity and higher directed Rezk completion |
| Weighted limits, Coends, Kan, & `JoinCat` | RAPL, LAPL, semantic end/coend weighted limits & colimits (`weighted_limit_as_end_equiv`, `WeightedColimitSet`, `coYoneda_representable_colimit_equiv`), pointwise Left/Right Kan extensions $\mathrm{Lan}_K \dashv K^* \dashv \mathrm{Ran}_K$, cofinality, `JoinCat` $\beta+\eta$, & Cone–Coslice `cone_coslice_adj_equiv` | Collage $\operatorname{Coll}(P)$ for arbitrary non-terminal profunctors $P$ |
| Sites, Descent, & `0`-axiom `Sheafify` | Grothendieck sieves, fibered categories in groupoids, effective descent cocycles (`effective_descent_trivialization_equiv`), Locality Theorem 20.1 (`Sheaf.sheafify_is_sheaf`), reflector $a_J \dashv \iota$, idempotence, finite-product preservation, & exponential sheaves | Ring-object lifting across arbitrary site morphisms and classical plus-construction comparison |
| Constructive schemes & $\mathbb{P}^1$ | Principal Zariski sieves $D_R(f)$, Laurent overlaps, $\Gamma(\mathbb{P}^1_R, \mathcal{O}) \simeq R$, non-affineness $\mathbb{P}^1_{\mathbb{F}_2} \not\simeq \mathbb{A}^1_{\mathbb{F}_2}$, & LCF-certified $H^i(\mathbb{P}^1_k, \mathcal{O}(n))$ ($n=-2..2$ over $\mathbb{F}_2, \mathbb{Q}$) | General graded `Proj`, $\mathbb{P}^n_A$ for arbitrary $n \ge 2$, and atlas-first qcqs gluing |
| Circle, `Groupoidify`, & `GrayCat` | $\pi_1(S^1) \simeq \mathbb{Z}$, `Groupoidify(WalkingEnd) ≃ Circle`, covariant `Groupoidify.map`, packaged `Groupoidify ⊣ Path` adjunction, & `GrayInterchanger.whiskering_ne` | Full Crans–Gray monoidal biclosed coherence |
| Simplicial, cubical, & Kan | `PathOut` tetrahedra, inner-face nerve composition, simplicial/cubical codegeneracies (`intervalCodegS0`, `cubeCodeg2_0/1`), `homdc`, & groupoidal `hcomp2` vs. directed horn non-filling | Full all-dimensional $\Delta$ degeneracy/Segal/Rezk nerve equivalence |
| LCCC, HITs, `AbelianCat`, & CAS | $\Sigma_u \dashv u^* \dashv \Pi_u$, `LCCC.frobenius_equiv`, `Pushout`, `Trunc0`, `AbelianCat` 6-Term Snake & LES (`< 1.5 s`), & LCF `BigInt` SNF/Gröbner/syzygy certificates | Unbounded derived $\infty$-categories (continued in **Volume I** via synthetic stable categories & t-structure hearts!) |
| Directed cone spectra (Ch. 32) | Marked Cone–Coslice $L_1 : \mathsf{Cat}_+ \to \mathsf{Cat}^{\langle\to\rangle} \dashv R_1$, bare-cone collapse, & relative cone-pair $H^1(\mathrm{Cone}(\mathrm{Bool}), \mathrm{Bool}; \mathbb{Z}) \simeq \mathbb{Z}$ | Higher directed stabilization $L_n \dashv R_n$ ($n \ge 2$) and directed smash products |
| `.en` surface, packages, & MathOps | `.en` parser/elaborator/tactics (`calc`, `obtain`, `ext`, `congr`, `universe`), incremental `.ensnap` builder, `< 190 KiB` gz zero-CDN browser prover, Challenge Comparator, & verified multi-volume book compiler | Formalized metatheory (confluence, strong normalization, canonicity) |

## F.2 Continuation In Volume I (*Synthetic & Computational Higher Algebra*)

Rather than treating stable homotopy theory and homological algebra as distant
future goals, **Volume I** (`books/vol1-higher-algebra/`) builds directly on
Volume 0's `0`-axiom library to formalize and informalize the Chapter 1
backbone of Lurie's *Higher Algebra*:

1. **Pointed Homotopy, Wedge/Smash Products, & $\Omega$-Spectra $\mathsf{Sp}$**
   ($\Sigma_* \dashv \Omega_*$, $\Sigma_* X \simeq_* S^1 \wedge X$, smash–mapping
   adjunction, and $E^n(T) \simeq [\Sigma^\infty T_+, \Sigma^n E]_{\mathsf{Sp}}$);
2. **Synthetic Stable Categories (`HA 1.1.1.9`), Exact Functors (`HA 1.1.4.1`),
   & Triangulated $h\mathcal{C}$ (`HA 1.1.2.14` / `1.1.3.6`)**;
3. **t-Structures & The Abelian Heart Theorem (`HA 1.2.1.11`)**, proving that
   $\mathcal{C}^\heartsuit = \mathcal{C}_{\ge 0} \cap \mathcal{C}_{\le 0}$
   instantiates Volume 0's `AbelianCat` (`Cat.Homology`) and automatically
   inherits the 6-Term Snake Lemma and Long Exact Sequence;
4. **Massey Exact Couples & LCF-Certified Spectral Sequences (`UCSS` & `AHSS`)**;
5. **Projective Resolutions & Certified Multiplicative Graded `Ext` Algebras**
   (`by cas_ext_mul` distinguishing polynomial $\mathbb{F}_2[x]/(x^2)$ from
   exterior Koszul $\mathbb{F}_2[x,y]$);
6. **Gabriel–Zisman Calculus of Fractions $W^{-1}\mathcal{C}$, Constructive Heart
   Kernels, & the Dold–Kan Correspondence (`HA §1.2.3 / §1.3.4`)**;
7. **Symmetric Monoidal Closed Categories, Day Convolution (`HA §2.2.6`), &
   Monoidal Smash on $\mathsf{Sp}$ (`HA §7.1.1`)**;
8. **Algebras `Alg`, Commutative Algebras `CAlg`, Modules `LMod`, Relative
   Tensor $M \otimes_A N$, & Barr–Beck Monadicity (`HA Ch. 3–4`)**;
9. **LCF-Certified Two-Sided Bar Resolution $\mathrm{Tor}^A_*$ & Cyclic
   Hochschild Homology $HH_*(A)$ (`by cas_bar_tor`, `by cas_hochschild`)**;
10. **Dualizable Objects, Categorical & Dennis Traces into $HH_0(A)$, &
    Projective $\leftrightarrow$ Dualizable $R$-Modules (`HA §4.6` & `§7.2.2`)**;
11. **Derivations, Square-Zero Extensions $B \oplus M$, Cotangent Complex
    $\mathbb{L}_{B/A}$, Deformation Obstructions, & Étale Lifting Invariance
    (`HA §§7.3–7.5`, `HA 7.5.1.1`)**; and
12. **LCF-Certified Symbolic Jacobian, $\Omega^1_{B/R}$, Naive Cotangent
    $H_0, H_1(\mathbb{L}_{B/R})$, & Arithmetic HKR Torsion Comparison (`by cas_cotangent`)**.
