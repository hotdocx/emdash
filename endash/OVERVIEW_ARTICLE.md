# `endash`: A Direct Glued-NbE Kernel for Functorial Type Theory, Univalent Foundations, Certified Higher Algebra, and Arithmetic Geometry

- **Manuscript Type**: Executive Overview Outline (`1.0.0`, Public Edition)
- **Date**: 2026-12-01
- **Full Research Paper**: [RESEARCH_PAPER.md](./RESEARCH_PAPER.md) ([PDF](./books/pdf/endash-research-paper.pdf))
- **Formal Specification**: [SPECIFICATION.md](./SPECIFICATION.md)
- **Language, Tactic, & Tooling Reference**: [LANGUAGE_AND_TOOLING_GUIDE.md](./LANGUAGE_AND_TOOLING_GUIDE.md)
- **Three-Volume Monograph Series**: [Volume 0 PDF](./books/pdf/endash-vol0-foundations.pdf) · [Volume I PDF](./books/pdf/endash-vol1-higher-algebra.pdf) · [Volume II PDF](./books/pdf/endash-vol2-algebraic-geometry.pdf) · [Series Manifest](./books/series.json)

---

## Abstract

We present **`endash`**, a standalone direct proof-assistant kernel, Lean-compatible `.en` surface elaborator, and LCF-certified computer-algebra platform for **Functorial Type Theory**. Unlike logical-framework encodings that axiomatize category theory via external rewrite systems and unification hints, `endash` implements strict $\omega$-categories (`StrictCat`), Gray meta-categories (`GrayCat`), $\infty$-groupoids (`Grpd`) with univalence, eventually-constant bitstream dualities $\mathcal{D} \cong \mathbb{Z}_2^\omega$, bunched Cartesian/ordered contexts, `Q`-free coinductive transformations, 2-periodic Grothendieck constructions, contextual directed higher inductive types, Yoneda-reindexed sheafification, and topological-height **Glued Normalization-by-Evaluation (`v-glued` / `v-glued-grpd`)** directly inside a compact TypeScript Trusted Computing Base (`17,430 LOC`) with **zero external runtime dependencies** and **zero postulated axioms**.

Across **`7,721` machine-verified `0`-axiom declarations** (`1,596` native standard-library declarations in `22` modules + `6,042` `.en` library declarations in `58` modules + `83` showcase declarations in `10` showcases), `endash` compiles and audits a **Three-Volume Machine-Checked Monograph Series** (`118` sections, `376` checked claims, `128` live literate `.en` blocks, and `10` literature cross-reference namespaces):
1. **Volume 0 — Functorial Type Theory: Univalent Foundations for Mathematics (`1.3.0-endash`, Ch. 1–33)**: Unifying Lean-style inductive mathematics, Homotopy Type Theory ($S^1$, univalence, Structure Identity Principle, Rezk completion, Grayson univalent symmetry), directed category theory (`WalkingEnd`, `WalkingArrow`, `JoinCat`, `Groupoidify ⊣ Path`, Twisted Arrow, Kan extensions, Grothendieck fibrations & straightening), Grothendieck sheafification (Locality Theorem 20.1), and homological algebra (general 6-term Snake & nonsplit LES).
2. **Volume I — Synthetic & Computational Higher Algebra (`1.1.0-endash`, Ch. 1–28, `49/49` Lurie *Higher Algebra* / *Symmetry* items proved)**: Spectra `Sp` & generalized cohomology, stable $(\infty,1)$-categories & the Abelian Heart Theorem (`HA 1.2.1.11`), Day convolution, Barr–Beck monadicity, dualizability & traces, Kähler differentials & the cotangent complex $\mathbb{L}_{B/A}$, Schreier–Sims / Todd–Coxeter LCF group theory (`by cas_group`), Morita/Azumaya algebras, free loop spaces $\mathcal{L}X = X^{S^1}$ & cyclic homology (`by cas_cyclic`), six-functor recollement & Verdier duality, Harder–Narasimhan filtrations & Bost slope vanishing, Fock–Gram / Weil representation / Rallis seesaw (`by cas_theta`), Smith Normal Form & DVR cokernel colengths (`by cas_smith`), finite Fourier–Gauss duality (`by cas_gauss`), regular Cauchy reals $\mathbb{R}_{\mathrm{Cauchy}}$ & forward-Taylor Dirichlet $\eta(s)$, choice-free spherical Behrend 3-AP-free sets, and Hilbert–Schmidt dispersion / Wolsey submodular greedy closure.
3. **Volume II — Synthetic & Computational Algebraic Geometry (`0.8.0-endash`, Ch. 1–26 + Appendices B & C, `55/55` Stacks/EGA/SGA/Weil/RH items proved & `39/39` 4-status `rh-spine-map.json` v2 concordance)**: Functor-of-points $\mathrm{Spec}(A)$, `QCoh` & faithfully flat `fppf` Amitsur descent, $\mathrm{Pic}(\mathbb{P}^1_R) \cong \mathbb{Z}$, Euler exact sequence & Serre duality, Gröbner Hilbert–Serre polynomials (`by cas_hilbert`), synthetic tangent bundles $TX = X^{\mathbb{D}}$, $K_0(\mathbb{P}^1_R) \cong \mathbb{Z}^2$, algebraic de Rham / Connes–HKR (`by cas_derham`), $\lambda$-rings & Grothendieck–Riemann–Roch, Joyal $\delta$-rings & Witt vectors $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, Lefschetz–Weil Frobenius traces (`by cas_lefschetz`), higher jets $\mathbb{D}_m$ & Hasse derivatives, sharp genus-1 Hasse curve RH ($t^2 \le 4q$), the **`2611.00789v1` short sign-only Deligne Frobenius Weil bound** modulo pre-1993 étale/Weak-Lefschetz geometry, and the de-seamed **5-Engine Constructive Zeta & Dirichlet GRH Spine** with universal `0`-axiom toy-model inhabitation (`sernau_bridge_toy_model_inhabited`).

---

## 1. Motivation: Collapsing the Logical-Framework & `Q`-Ladder Detour

Formalizing higher category theory, algebraic topology, and arithmetic algebraic geometry in proof assistants traditionally confronts a trilemma:

1. **Analytic Models Over Classical Set/Type Theory**: Encoding $(\infty,1)$-categories as quasi-categories (Joyal–Lurie) in classical type theory requires extensive combinatorial horn-filling infrastructure and routinely invokes non-computational choice (`Classical.choice`), severing definitional computation from categorical universal properties.
2. **Purely Groupoidal Synthetic Foundations**: Homotopy Type Theory (HoTT) treats invertible paths natively, yet every morphism in a pure HoTT type is invertible, precluding native directed functors, adjunctions, lax transformations, or non-invertible monoids without re-encoding categories analytically.
3. **Rewrite-Rule Logical-Framework Encodings**: Earlier logical-framework formalizations (`emdash` v3.2 in Lambdapi, ~27.1k LOC, 1,156 rewrite rules, 210 unification hints) showed that functorial type theory expresses directed categories synthetically, but required a ~3,000-line profunctor/`Q`-valued identity ladder (`UProf`, `homd_id_int`, iterated `TotalOp`) and an external OCaml rewrite checker.

**`endash` resolves all three obstacles simultaneously** by implementing settled functorial type theory directly as a **bidirectional TypeScript Glued-NbE kernel** whose trusted core checks explicit proof terms without metavariables, unification hints, or postulated axioms (`GlobalEnv` tracks transitive `axiomsUsed` sets in $O(1)$ and enforces static proof/data separation via `THEOREM_DATA_PROJECTION`).

---

## 2. Six Structural Safeguards of the Direct Glued-NbE Calculus

1. **`StrictCat(u)` vs. `GrayCat(u)` Stratification**: `CatCart(u)` lives in `StrictCat` (where middle-four interchange holds judgmentally), whereas `CatLax(u)` lives in `GrayCat` (where Cartesian diagonal contraction is statically rejected, preserving distinct horizontal whiskering paths `GrayInterchanger.whiskering_ne`).
2. **Canonical Bitstream Duality $\mathcal{D} \cong \mathbb{Z}_2^\omega$**: Dimension-1 `Op` ($T$) and total `TotalOp` ($O$) generate $\mathcal{D}$, represented canonically as `{ diff: bigint, tail: boolean }` and closed in $O(1)$ bitwise operations under `homShift` and `familyBaseShift` ($T \mapsto C_2 \mapsto C_3 \mapsto \dots$).
3. **Bunched Modal Contexts `,` vs. `;`**: Comma bunches `,` curry into `Cart(A, B)` while semicolon stages `;` curry into `Functor(A, B)` / `Functord(E, D)`, statically rejecting cross-stage exchange and ill-moded diagonal `Hom_A(x, x)`.
4. **Generic Functorial Variables $\mathbf{x} :^f A$**: Functor conversion $F \equiv G : A \to B$ evaluates $F(\mathbf{x})$ and $G(\mathbf{x})$ at a fresh functorial neutral variable in $O(1)$ steps while computing higher `.atHom` actions lazily via `lift` / `laxLift` (distinguishing $\mathrm{id}_{\mathrm{WalkingEnd}} \not\equiv \mathrm{Const}(\mathrm{base})$ even though $\mathrm{Obj}(\mathrm{WalkingEnd}) \equiv \mathbf{1}$).
5. **Substitution-Stable Došen Spines & `Q`-Free `Transf(±)` / `Sigma(±)`**: Morphisms normalize to associative spines $[f_n, \dots, f_1]$ with strict Leibniz transformation action and 2-periodic polarized Grothendieck constructions $\Sigma^\pm(K, E)$, making open-family $\Sigma(\pm)$ associativity and Yoneda `PathOut` $\beta$-laws hold judgmentally by `refl`.
6. **Topological-Height Glued NbE & `BigInt` `v-nat-lit`**: Global definitions carry topological height $h(d)$ and evaluate lazily as glued nodes with $O(1)$ speculative same-head congruence and height-ordered fallback forcing, paired with `BigInt` `v-nat-lit` numerals and `@[simpl_nomatch]` / `#probe` unfolding controls (`5.6×–14.3×` faster `.en` builds and `2.42×` smaller `.ensnap` DAG bundles with 100% definitional completeness).

---

## 3. Three-Volume Formalization Summary

### 3.1 Volume 0 — *Functorial Type Theory* (`1.3.0-endash`, Ch. 1–33)
- **Classical, Combinatorial, & Univalent Symmetry**: `Lean.Init.Data.List` subsumption, `Fintype1`, Pigeonhole, permutations & sign ($|A_n|\cdot 2 = n!$), Grayson loop-group symmetry $(BG, \mathrm{sh}_G)$, principal $G$-torsors, Lagrange, and Burnside.
- **HoTT, Univalence, & Localization HITs**: $\Omega(S^1) \simeq \mathbb{Z}$, `¬IsSetGrpd Circle`, Structure Identity Principle Theorem 15.3, `(R ≅ S) ≃ (R = S)` on `CommRing1`, Rezk completion, `JoinCat(A, B)`, and `Groupoidify(WalkingEnd) ≃ Circle` (`Groupoidify ⊣ Path`).
- **Category Theory, Fibrations, Sheaves, & Homology**: Došen adjunctions, LCCC $\Sigma_u \dashv u^* \dashv \Pi_u$, weighted (co)limits, Twisted Arrow, Kan extensions, **Grothendieck Fibrations & Straightening–Unstraightening**, Yoneda-reindexed `Sheafify` HIT (**Locality Theorem 20.1**), general 6-term Snake, and LCF-certified $\mathbb{P}^1$ Čech cohomology.

### 3.2 Volume I — *Synthetic & Computational Higher Algebra* (`1.1.0-endash`, Ch. 1–28, `49/49` HA)
- **Spectra, Stable `Ext`, & the Abelian Heart**: $\Omega$-spectra `Sp`, $E^n(T) \simeq \pi_{-n}\,\mathrm{map}_{\mathsf{Sp}}(\Sigma^\infty T_+, E)$, HA Thm. 1.1.2.14 `AbGroup` enrichment, triangulated $h\mathcal{C}$, **The Abelian Heart Theorem (`HA 1.2.1.11`, `heartToAbelianCat`)**, smash products, and LCF-certified `Ext`/`Tor` & UCSS/AHSS spectral sequences (`by cas_ext`, `by cas_spectral_seq`).
- **Day Convolution, Barr–Beck, Cotangent $\mathbb{L}_{B/A}$, Morita, Cyclic Homology, & Six Functors**: Bounded Dold–Kan, Day convolution $F \circledast G$, relative tensor $M \otimes_A N$, Barr–Beck monadicity, dualizability & Dennis trace, Kähler differentials & Hensel étale invariance (`@ha[7.5.1.1]`), Schreier–Sims / Todd–Coxeter CGT (`by cas_group` on $A_5$), Morita/Azumaya algebras, free loop spaces $\mathcal{L}X = X^{S^1}$ & Goodwillie cyclic homology (`by cas_cyclic`), and six-functor recollement & Verdier duality.
- **Slopes, Weil Seesaw, Smith Colengths, Cauchy Eta, Spherical Behrend, & Dispersion**: Harder–Narasimhan concavity & Bost slope vanishing, Fock–Gram / Weil representation / $m$-step Rallis seesaw (`by cas_theta`), Smith Normal Form & DVR cokernel colengths (`by cas_smith`, `dvr_colength_le_val_of_smith`), finite Fourier–Gauss duality (`by cas_gauss`), regular Cauchy reals $\mathbb{R}_{\mathrm{Cauchy}}$ with Bishop tightness, forward-Taylor $\eta(s)$ (`not_isNontrivialZetaZero_three_quarters`), **choice-free spherical Behrend 3-AP-free sets (`exists_spherical_behrend_three_term_free`)**, and **Hilbert–Schmidt dispersion + Wolsey submodular greedy (`enough_forms_of_hs_dispersion`, `long_forms_height_closure`)**.

### 3.3 Volume II — *Synthetic & Computational Algebraic Geometry* (`0.8.0-endash`, Ch. 1–26 + App. B & C, `55/55` AG & `39/39` v2 RH Spine)
- **Schemes, `fppf` Descent, Picard, Serre Duality, $K_0$, GRR, Witt, & Lefschetz–Weil**: `Spec(A)`, Zariski `QCoh` & `fppf` Amitsur descent, $\mathrm{Pic}(\mathbb{P}^1_R) \cong \mathbb{Z}$, Euler exact sequence & Serre duality, Gröbner Hilbert–Serre polynomials (`by cas_hilbert`), synthetic tangent $TX = X^{\mathbb{D}}$, $K_0(\mathbb{P}^1_R) \cong \mathbb{Z}^2$, algebraic de Rham / Connes–HKR (`by cas_derham`), $\lambda$-rings & Grothendieck–Riemann–Roch, Witt $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, and Lefschetz–Weil Frobenius traces (`by cas_lefschetz`).
- **Sharp Curve RH, Sign-Only Deligne Weil Bound (`2611.00789v1`), & 4-Status Dirichlet GRH Spine**: Hasse–Schmidt derivatives, Stepanov multiplicity (`by cas_stepanov` + odd-$\mathbb{F}_q$ `universal_odd_char_weierstrass_stepanov_bound`), **sharp genus-1 Hasse bound `sharp_genus1_hasse_trace_sq_le_four_q` ($t^2 \le 4q$)**, **`2611.00789v1` sign-only Deligne Frobenius bound (`deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`)** modulo pre-1993 étale/Weak-Lefschetz assumptions, and the 4-status [`rh-spine-map.json`](./books/catalogs/rh-spine-map.json) v2 (`28` universal + `5` certified-instances + `3` pre-2026 classical literature + `3` 2026 bridge) culminating in the de-seamed `sernau_dirichlet_grh_spine_from_literature_and_star_bridge` + universal `0`-axiom `sernau_bridge_toy_model_inhabited`.

---

## 4. Public Library SHA-256 Pins

Every public library source file below is distributed verbatim in [`stdlib/`](./stdlib/) and `@hotdocx/endash-stdlib`, with `0` postulated axioms:

| Layer / Module | Public Path | Witness `0`-Axiom Symbol | SHA-256 Digest |
| --- | --- | --- | --- |
| Higher Algebra `.en` Showcase | `stdlib/en/HigherAlgebraShowcase.en` | `SpectralSeq.ahss_ku_rp2_torsion_cert` | `ad8a37ecc25bc46de01d2e0ea79e775018c3e65e92e3146282422c5444d13c8c` |
| Sign-Only Deligne Weil Bound | `stdlib/en/AlgebraicGeometry/DeligneSignOnlyWeilBound.en` | `AlgebraicGeometry.deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz` | `162a669b3ad53d157661011a3430d18bdb6737dce580e39a77aeb52983097a31` |
| Spherical Behrend & `ColengthDvd` | `stdlib/en/HigherAlgebra/BehrendSparsityAndColengthDvd.en` | `HigherAlgebra.exists_spherical_behrend_three_term_free` | `51289944a1a889aa98101e3d95fadf0221f36b6d73db0509b0ab0374db913c92` |
| `PrimeSums`, Dispersion, & Wolsey | `stdlib/en/HigherAlgebra/PrimeSumsDispersionWolsey.en` | `HigherAlgebra.enough_forms_of_hs_dispersion` | `9699dd63f7e480c7ecff8e09c949cf9992d0eb472738a8a63876bafcca386fc0` |
| De-Seamed Constructive Zeta Spine | `stdlib/en/AlgebraicGeometry/ConstructiveZetaSpine.en` | `AlgebraicGeometry.sernau_bridge_toy_model_inhabited` | `d11efdffb134b3ba643be4353c0e55f4753acea8d3f03aa1478bdb80a043c65a` |
