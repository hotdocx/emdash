<a id="appendix-notation"></a>

# Appendix A. Notation

This appendix records the compact mathematical notation used throughout
**Volume 0** and its correspondence to active `endash` kernel formers and
`0`-axiom standard-library witnesses.

## Foundational, Categorical, And Geometric Notation

| Book notation | Reading | Active `endash` witness / former |
| --- | --- | --- |
| `Grpd(u)`, `StrictCat(u)`, `GrayCat(u)` | groupoid, strict-functor category, and Gray-category universes | kernel universes (`Type u` in `.en` for `Grpd(u)`) |
| $a \to_C b$ | hom-category / 1-arrow classifier from $a$ to $b$ in $C$ | `Hom(C, a, b)` |
| $F : A \vdash B$ or $[A, B]$ | strict functors with lax transformations | `FunCatLax A B` |
| $\operatorname{Cart}(A, B)$, $\mathsf{Cat}_{\mathrm{cart}}$ | Cartesian functor category (strict transformations) and family coefficient | `FunCatCart A B` / `CatCart` |
| $A,B:\mathsf{WeakCat}(u)$ | weak categories with weak or lax arrows | `WeakCat`, `WeakMap`, `LaxMap` |
| Coherent transformation | arrow of the coherent Hom, with a comparison on a whole input Hom | `WCoherent`, `WLocalComparison` |
| $T(C), C_2(C), R(C), O(C)$ | bitstream dualities `{ diff, tail, evenTail? }`: `op`, `co`, `coAbove2`, `totalOp` | `OP_DUALITY`, `CO_DUALITY`, `CO_ABOVE2_DUALITY`, `TOTAL_OP_DUALITY` |
| $\Gamma, x : A$ vs. $\Gamma ; x :^f A$ | bunched context: Cartesian sibling vs. directed functorial step | `src/context.ts` bunched context |
| $F[x]$, $F[f]$ | functor object action and hom-functor / arrow action | `fapp0`, `fapp1` |
| $\eta : F \Rightarrow G$, $\eta_x$, $\eta[f]$ | transformation, component and Došen off-diagonal action | `tapp0`, `tapp1`, `Adjunction.dosen_cut_right` |
| $\Sigma^{\pm}_K E$, $\Pi_K E$ | 2-periodic Grothendieck total category and coherent section category | `Sigma(+/-)`, `Pi`, `LCCC.sigma_pullback_equiv` |
| $\operatorname{Hom}^d_E(u, v)[f]$ | direct `Q`-free dependent hom & mixed-variance cubical dependent hom | `homd`, `homdc`, `Cubical.homdc_representable_beta` |
| $\mathsf{Path}(A)$ | equality-path category of a groupoid $A : \mathsf{Grpd}(u)$ | `Path(A)`, `SIP.PathCat1` |
| $W, *, \ell$ | `WalkingEnd`, its base object, and its non-invertible loop | `WalkingEnd.Cat`, `WalkingEnd.base`, `WalkingEnd.loop` |
| $\mathsf{encode}, \mathsf{power}$ | `WalkingEnd` encoder, loop powers, and carrier equivalence with $\mathbb{N}$ | `WalkingEnd.encode`, `WalkingEnd.power`, `WalkingEnd.homEquivNat` |
| $S^1, \mathsf{base}, \mathsf{loop}, \mathbb{Z}$ | higher inductive Circle and signed integers with $\Omega(S^1) \simeq \mathbb{Z}$ | `Circle.base`, `Circle.loop`, `Circle.loopSpaceEquivInt` |
| $\mathsf{Groupoidify}(C) \dashv \mathsf{Path}$ | free groupoidal localization HIT and reflection adjunction | `Groupoidify.Carrier`, `Groupoidify.map`, `Groupoidify.path_reflection_equiv` |
| $A \star B$, $\mathbf{1} \star X$ | computational directed join and left directed cone | `JoinSpectra.JoinCat`, `JoinSpectra.cone_coslice_adj_equiv` |
| $\Sigma_u \dashv u^* \dashv \Pi_u$ | sum, reindexing, product and Frobenius for type families | `LCCC.sigma_pullback_equiv`, `LCCC.pullback_pi_equiv`, `LCCC.frobenius_equiv` |
| $\mathrm{Pushout}(f, g)$, $\|X\|_0$ | homotopy pushout and 0-truncation HITs | `Spectra.pushout_universal_equiv`, `Spectra.trunc0_universal_equiv` |
| $\mathsf{Str}_{P,H}(\mathcal{X})$, $\operatorname{Rezk}(\mathcal{A})$ | structured univalent 1-categories (`SIP`) and Rezk completion | `SIP.sip_univalent_cat1`, `SIP.comm_ring_iso_equiv_eq`, `SIP.indiscrete_bool_rezk_completion` |
| $a_J P$, $\eta_P : P \to a_J P$ | cover completion and maps to a set-valued sheaf | `Sheaf.sheafify_is_sheaf`, `Sheaf.sheafify_universal_equiv` |
| $D_R(f)$, $\Gamma(\mathbb{P}^1_R, \mathcal{O})$, $H^i(\mathbb{P}^1_k, \mathcal{O}(n))$ | Zariski principal sieve, $\mathbb{P}^1$ global sections, & Čech cohomology | `Geometry.zariskiPrincipalSieve`, `Geometry.p1_global_sections_equiv_base`, `Geometry.P1_Om2_D_F2` |
| `ListCat(C)`, $L_1 \dashv R_1$ | Lean `List` monoid bridge and marked directed Cone–Coslice adjunction | `WalkingEnd.toListUnit_comp`, `DirectedSpectra.marked_cone_coslice_adj_equiv` |

## Homological And Certified-CAS Notation

| Book notation | Reading | Active `endash` witness |
| --- | --- | --- |
| $A \oplus B, 0$ | additive biproduct and zero object | `PreadditiveCat`, `AdditiveCat`, `Biproduct.eta` |
| $J \dashv K$, $Q \dashv I$, $\operatorname{Coim}(f) \stackrel{\sim}{\to} \operatorname{Im}(f)$ | kernel/cokernel adjunctions and Abelian normality | `Kernel.adjunction_univ`, `Cokernel.adjunction_univ`, `AbelianCat` |
| $H_n(C_\bullet)$, $\delta_n$, $\partial$ | maps between windows, exactness at the middle and the six-term snake on abelian groups | `Homology.map_comp`, `LES.exact_at_HB`, `Snake.six_term_exact` |
| $P A Q = D$ (`BasisChange`) | Change of basis with both inverses over $\mathbb{Z}$ or $k[x]$ | `IntRing.BasisChange`, `F2Poly.BasisChange`, `IntRing.bockstein_nonsplit` |

## Executable `.en` Surface Syntax

In `.en` modules and literate ```` ```en ```` blocks, authors write `universe u v`,
`inductive`, `structure`, `class`, `instance`, `def`, `theorem`, destructuring
`let ⟨a, b⟩ := ...`, `calc` chains over `=` and `≃`, and tactic scripts
(`intro`, `apply`, `exact`, `rfl`, `rw`, `symm`, `trans`, `ext`, `funext`,
`congr`, `obtain`, `cases`, `induction`, `·` subgoal bullets, and `by cas_*`),
all desugaring deterministically into explicit `endash` Core terms.
