<a id="chapter-6"></a>

# Chapter 6. Calculus of Fractions, Constructive Heart Kernels, and the Dold–Kan Correspondence

Derived categories sit at the crossroads of categorical localization and
homotopical algebra. Classically, one passes from chain complexes
$\mathrm{Ch}(\mathcal{A})$ to the derived category
$\mathcal{D}(\mathcal{A}) = \mathrm{Ch}(\mathcal{A})[W_{\mathrm{qis}}^{-1}]$ by
inverting quasi-isomorphisms (@ha[1.3.4.1] / @kerodon[01AD],
[Verdier 1996](#ref-verdier)), extracts ordinary Abelian kernels and cokernels
inside a t-structure heart via truncated homotopy fibers and cofibers
(@ha[1.2.1.10] / @kerodon[019K]), and connects connective chain complexes to
simplicial Abelian groups through the **Dold–Kan correspondence**
(@ha[1.2.3.7] / @kerodon[007N]).

In this chapter we formalize all three pillars synthetically and constructively
in `CategoryTheory.Localization` and `HigherAlgebra.DoldKanDerived` (`0` axioms),
building directly on Volume 0's adjunctions (@vol0[chapter-12]), reflective
`Sheafify` localization (@vol0[chapter-20]), simplicial `PathOut` shapes
(@vol0[chapter-29]), and `AbelianCat` (@vol0[chapter-31]).

> **Alignment Box 6.1 — Multi-Source Synthesis: Localization, Heart Kernels, & Dold–Kan (@ha[1.3.4.1], @ha[1.2.1.10], @ha[1.2.3.7] / @stacks[04VB] / @cisinski[10.3] / @mathlib[AlgebraicTopology.DoldKan]).**
>
> - **Classical Simplicial & Setoid Approach (*Higher Algebra* §§1.2.1–1.3.4, [Stacks](#ref-stacks) `04VB`, [Cisinski](#ref-cisinski) Ch. 10, [Mathlib](#ref-mathlib)):**
>   Gabriel–Zisman localization $W^{-1}\mathcal{C}$ quotients spans of morphisms
>   under an external equivalence relation requiring left Ore squares and
>   cancellability, while Dold–Kan quotients simplicial Abelian groups by the
>   sum of degenerate subobjects $\sum s_i(A_{n-1})$.
> - **Synthetic & Constructive `endash` Formulation (`CategoryTheory.Localization`, `HigherAlgebra.DoldKanDerived`, `0` axioms):**
>   1. `LeftMultiplicativeSystem1` (@stacks[04VB], @cisinski[10.3]) packages
>      identities, composition closure, left Ore square fillers, and left
>      cancellability, proving roof composition `composeLeftRoof_ore_commutes`
>      (@stacks[04VC]), reflective Bousfield $W_L$-locality
>      `reflective_local_hom_equiv` (@cisinski[7.5], @stacks[05R8]), and full
>      2-out-of-3 closure for functorial quasi-isomorphisms
>      (`quasiIso_two_out_of_three_right`, `quasiIso_two_out_of_three_left`);
>   2. `derive_heart_kernel_from_trunc_fiber` and
>      `derive_heart_cokernel_from_trunc_cofiber` derive Volume 0's exact
>      `Abelian.KernelData` and `Abelian.CokernelData` directly from
>      $\tau_{\ge 0}\mathrm{fib}(f)$ and $\tau_{\le 0}\mathrm{cofib}(f)$ +
>      t-structure orthogonality (@ha[1.2.1.10]);
>   3. `doldKanGamma` and Moore normalization `MooreN1` construct explicit
>      mutually inverse equivalences $N\Gamma(C) \simeq C$ (`doldKan_N_Gamma_equiv`,
>      boundary-compatible via `doldKan_N_Gamma_boundary_compat`) and the
>      degeneracy splitting $A_1 \simeq N_1(A) \oplus A_0$
>      (`doldKan_Gamma_N_splitting_equiv`).
> - **Anti-Collapse Soundness Controls (`NC-15a` Part 2):**
>   - `nonOreSpan_fails_leftOre` proves that the non-Ore span category
>     $1 \leftarrow 0 \to 2$ refutes `SatisfiesLeftOre` into `Empty`;
>   - `zeroMap_Z2_not_quasiIso` proves $0 : \mathbb{Z}/2\mathbb{Z}[0] \to 0$
>     refutes `IsFunctorWeakEquiv`; and
>   - `unnormalized_degeneracy_nonzero` proves $s_0(1) \neq 0$ before Moore
>     normalization while `mooreN1_constZ2_vanishes` proves $N_1(\mathrm{const}_{\mathbb{Z}/2}) \simeq 0$!

## 6.1 Gabriel–Zisman Calculus of Left Fractions and Bousfield Reflectors

Let $\mathcal{C}$ be a 1-category equipped with a morphism predicate $W$. In
`CategoryTheory.Localization`, `LeftMultiplicativeSystem1` (@stacks[04VB],
@cisinski[10.3], @mathlib[CategoryTheory.Localization]) equips $W$ with:

1. **Identity & Composition Closure:** $\mathrm{id}_X \in W$ and
   $s, t \in W \implies t \circ s \in W$;
2. **Left Ore Square Condition:** every cospan $X' \xleftarrow{s \in W} X \xrightarrow{f} Y$
   completes to a commuting square $t \circ f = f' \circ s$ with $t \in W$;
3. **Left Cancellation:** if $f \circ s = g \circ s$ for $s \in W$, there exists
   $t \in W$ equalizing $t \circ f = t \circ g$.

Given composable left roofs $X \xrightarrow{f} Y' \xleftarrow{s \in W} Y$ and
$Y \xrightarrow{g} Z' \xleftarrow{t \in W} Z$, applying the left Ore condition
to $(s, g)$ yields a roof $X \xrightarrow{g' \circ f} Z'' \xleftarrow{s' \circ t \in W} Z$
whose Ore square commutes (`composeLeftRoof_ore_commutes`, @stacks[04VC]). When
$L : \mathcal{C} \rightleftarrows \mathcal{D} : \iota$ is a reflective Bousfield
localization (@cisinski[7.5], generalizing Volume 0's `Sheafify` reflector
@vol0[chapter-20]), `reflective_local_hom_equiv` proves that every $\mathcal{D}$-object
is local with respect to $W_L := \{f \mid L(f) \text{ is iso}\}$. Conversely,
omitting the Ore axiom breaks roof composition (`nonOreSpan_fails_leftOre`,
`NC-15a` Part 2a).
<!-- evidence:VOL1-CH6-GABRIEL-ZISMAN-ROOFS -->

## 6.2 Functorial Weak Equivalences and Quasi-Isomorphism 2-Out-Of-3

Given any homological functor $H : \mathcal{C} \to \mathcal{D}$ (such as degree-$n$
homology $H_n : \mathrm{Ch}(\mathcal{A}) \to \mathcal{A}$ in @vol0[chapter-31]),
define `IsFunctorWeakEquiv C D H f` to hold when $H(f)$ is an isomorphism in
$\mathcal{D}$ (@ha[1.3.4.1], @kerodon[01AD]). Because isomorphisms compose and
cancel on both sides:

- `weakEquiv_id` and `weakEquiv_comp` establish identity and composition closure;
- `quasiIso_two_out_of_three_right` proves that if $f$ and $g \circ f$ are
  quasi-isomorphisms, then $g$ is a quasi-isomorphism ($g^{-1}_{H} := H(f) \circ H(g \circ f)^{-1}$);
- `quasiIso_two_out_of_three_left` proves that if $g$ and $g \circ f$ are
  quasi-isomorphisms, then $f$ is a quasi-isomorphism ($f^{-1}_{H} := H(g \circ f)^{-1} \circ H(g)$);
- `zeroMap_Z2_not_quasiIso` (`NC-15a` Part 2b) refutes quasi-isomorphism on the
  zero morphism $\mathbb{Z}/2\mathbb{Z}[0] \to 0$.
<!-- evidence:VOL1-CH6-QUASI-ISO-TWO-OF-THREE -->

## 6.3 Constructive Heart Kernels and Cokernels via Truncated Fibers

Chapter 3 builds the abelian structure from `HeartBBDData`
(@ha[1.2.1.11]). Where do its kernel and cokernel data come
from? The familiar prescription (@ha[1.2.1.10], @kerodon[019K],
@stacks[010Q]) suggests

$$
\ker_{\heartsuit}(f : X \to Y) := \tau_{\ge 0}\,\mathrm{fib}(f),
\qquad
\mathrm{coker}_{\heartsuit}(f : X \to Y) := \tau_{\le 0}\,\mathrm{cofib}(f).
$$

In `HigherAlgebra.DoldKanDerived` the proof takes
`TruncatedFiberHeartSpec`. Its projection is killed by $f$.
It supplies the coconnectivity of the truncation and the lift
of each $g:T\to X$ from a heart object with $fg=0$, with the
required factorization and uniqueness. The truncation is
connective by the t-structure, so it belongs to the heart.
`derive_heart_kernel_from_trunc_fiber` packages the kernel
there. The dual `derive_heart_cokernel_from_trunc_cofiber` uses
`TruncatedCofiberHeartSpec`. Existence of these specifications
does not follow here from the two predicates on objects.

<!-- evidence:VOL1-CH6-HEART-TRUNCATED-KERNELS -->

## 6.4 Constructive Bounded Dold–Kan Correspondence ($N \rightleftarrows \Gamma$)

Between truncated simplicial Abelian groups `SimplicialAb1` ($A_1 \underset{d_1}{\overset{d_0}{\rightrightarrows}} A_0$
with degeneracy $s_0 : A_0 \to A_1$ satisfying $d_0 s_0 = \mathrm{id} = d_1 s_0$)
and connective two-term chain complexes `ConnectiveChain1` ($\partial : C_1 \to C_0$),
the Moore normalization functor $N_1(A) := \ker(d_0)$ with differential
$\partial := d_1|_{N_1(A)}$ and its inverse
$\Gamma_1(C) := C_1 \oplus C_0$ (`doldKanGamma`, with $d_0(c_1, c_0) = c_0$,
$d_1(c_1, c_0) = \partial(c_1) + c_0$, $s_0(c_0) = (0, c_0)$) satisfy
(@ha[1.2.3.7], @kerodon[007N], @stacks[019D], @mathlib[AlgebraicTopology.DoldKan]):

| Dold–Kan Theorem (`HigherAlgebra.DoldKanDerived`) | Mathematical Statement | Proof Mechanism |
| --- | --- | --- |
| `doldKan_N_Gamma_equiv` | $N_1(\Gamma(C)) \simeq C_1$ | Projection $(c_1, 0) \mapsto c_1$ on $\ker(d_0)$ |
| `doldKan_N_Gamma_boundary_compat` | $d_1(\iota(c_1)) = \partial(c_1)$ | Group identity $0$ on the degenerate summand |
| `doldKan_Gamma_N_splitting_equiv` | $A_1 \simeq N_1(A) \oplus A_0$ | Constructive idempotent splitting $a_1 \mapsto (a_1 - s_0 d_0 a_1,\; d_0 a_1)$ |
| `unnormalized_degeneracy_nonzero` / `mooreN1_constZ2_vanishes` | $s_0(1) \neq 0$ in $A_1$, while $N_1(\mathrm{const}_{\mathbb{Z}/2}) \simeq \mathbf{1}$ | `NC-15a` Part 2c Moore normalization necessity |

<!-- evidence:VOL1-CH6-DOLD-KAN-CORRESPONDENCE -->

## 6.5 Verified Literate `.en` Session

```en
import CategoryTheory.Localization
import HigherAlgebra.DoldKanDerived

#check CategoryTheory.composeLeftRoof_ore_commutes
#check CategoryTheory.quasiIso_two_out_of_three_right
#check HigherAlgebra.derive_heart_kernel_from_trunc_fiber
#check HigherAlgebra.doldKan_N_Gamma_equiv
#check HigherAlgebra.doldKan_Gamma_N_splitting_equiv
#print axioms HigherAlgebra.doldKan_Gamma_N_splitting_equiv
```

Attempting to forge a left Ore completion arrow between the non-communicating
legs of `SpanCat` ($1 \leftarrow 0 \to 2$) fails closed in the kernel (`NC-15a`
Part 2a):

```en invalid
-- NC-15a Part 2a: SpanCat has Hom(1, 2) = Empty, blocking non-Ore roof composition!
def badOreArrow : CategoryTheory.spanHom CategoryTheory.spanO1 CategoryTheory.spanO2 := ()
```
