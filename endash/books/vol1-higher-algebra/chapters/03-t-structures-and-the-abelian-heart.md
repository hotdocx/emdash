<a id="chapter-3"></a>

# Chapter 3. t-Structures and the Abelian Heart Theorem

A central structural miracle of higher algebra—discovered for triangulated
categories by Beilinson, Bernstein, and Deligne ([BBD 1982](#ref-bbd)) and
lifted to stable $\infty$-categories by Lurie ([Lurie 2017](#ref-lurie-ha),
§1.2.1)—is that although a stable category $\mathcal{C}$ is *never* abelian
unless it is contractible (because every morphism in a stable category has a
homotopy fiber and cofiber, which would force monomorphisms and epimorphisms to
split), equipping $\mathcal{C}$ with a **t-structure** $(\mathcal{C}_{\ge 0}, \mathcal{C}_{\le 0})$
carves out a full subcategory

$$
\mathcal{C}^\heartsuit := \mathcal{C}_{\ge 0} \cap \mathcal{C}_{\le 0},
$$

called the **heart**, which is an honest **abelian category** (@ha[1.2.1.11],
@kerodon[019L]).

In `endash`, this theorem is more than an isolated milestone: it is the
**architectural bridge between Volume I and Volume 0**. In
`stdlib/en/HigherAlgebra/TStructureHeart.en`, `heartToAbelianCat` proves that
$\mathcal{C}^\heartsuit$ directly inhabits the exact `AbelianCat` type constructed
in Volume 0 (@vol0[chapter-31]), unlocking Volume 0's entire homological algebra
library—monic kernels, epic cokernels, biproduct $\eta$-decomposition,
$\mathrm{Coim}(f) \simeq \mathrm{Im}(f)$, the **6-Term Snake Lemma**, and the
**Long Exact Sequence**—without re-proving a single diagram chase!

> **Alignment Box 3.1 — t-Structures & the Abelian Heart (@ha[1.2.1.1] / @kerodon[019D] and @ha[1.2.1.11] / @kerodon[019L]).**
>
> - **Classical Simplicial Approach (*Higher Algebra* Def. 1.2.1.1 & Thm. 1.2.1.11):**
>   A t-structure on $h\mathcal{C}$ specifies full subcategories
>   $(\mathcal{C}_{\ge 0}, \mathcal{C}_{\le 0})$ with $\mathrm{Hom}(X, Y[-1]) = 0$,
>   shift closure $\mathcal{C}_{\ge 0}[1] \subseteq \mathcal{C}_{\ge 0}$ and
>   $\mathcal{C}_{\le 0}[-1] \subseteq \mathcal{C}_{\le 0}$, and truncation fiber
>   sequences $\tau_{\ge 0} X \to X \to \tau_{\le -1} X$. Kernels and cokernels in
>   $\mathcal{C}^\heartsuit$ are $\tau_{\ge 0}\mathrm{fib}(f)$ and
>   $\tau_{\le 0}\mathrm{cofib}(f)$, and octahedral normality establishes
>   $\mathrm{Coim}_{\heartsuit}(f) \simeq \mathrm{Im}_{\heartsuit}(f)$.
> - **Synthetic `endash` Formulation (`HigherAlgebra.TStructureHeart`, `0` axioms):**
>   `TStructure` formalizes connective/coconnective predicates `IsConn` / `IsCoconn`,
>   shift stability, Hom-orthogonality $\mathrm{Hom}_{h\mathcal{C}}(X[1], Y) = 0$,
>   and $(\tau_{\ge 0}, \tau_{\le 0})$ over Volume 0's `PreadditiveCat`
>   (@vol0[chapter-7], @vol0[chapter-12], @vol0[chapter-30], @vol0[chapter-31]).
>   `HeartObj` is the Sigma full subcategory $\Sigma_{X} (\mathrm{IsConn}(X) \times \mathrm{IsCoconn}(X))$
>   whose Hom-sets are definitionally `preHom P u.fst v.fst`, making biproduct
>   transfer transparent and packaging `heartToAbelianCat : ... -> AbelianCat`
>   with `0` axioms.
> - **Anti-Collapse Soundness Guard (`NC-14a` Part 2b):**
>   `heart_shifted_in_heart_iso_zero` proves that if $A \in \mathcal{C}^\heartsuit$
>   and $A[1] \in \mathcal{C}_{\le 0}$ (so $A[1] \in \mathcal{C}^\heartsuit$),
>   orthogonality forces $\mathrm{id}_{A[1]} = 0$ and hence $A \simeq 0$
>   (`Iso1 C A 0`); concretely, `aHeartObj_susp_not_in_heart` proves that a
>   non-zero $\mathbb{F}_2$ heart object strictly exits $\mathcal{C}^\heartsuit$
>   upon suspension.

## 3.1 t-Structures, Hom-Orthogonality, and the Heart Full Subcategory

Given a preadditive homotopy category $(P, 0, [1], [-1])$, a **t-structure**
`TStructure P zeroObj susp loop` (@ha[1.2.1.1], @kerodon[019D]) consists of:

1. connective and coconnective membership families $\mathrm{IsConn}, \mathrm{IsCoconn} : \mathrm{Obj}(P) \to \mathsf{Type}$
   containing $0$;
2. shift closure $X \in \mathcal{C}_{\ge 0} \implies X[1] \in \mathcal{C}_{\ge 0}$
   and $Y \in \mathcal{C}_{\le 0} \implies Y[-1] \in \mathcal{C}_{\le 0}$;
3. **Hom-orthogonality:** for every $X \in \mathcal{C}_{\ge 0}$, $Y \in \mathcal{C}_{\le 0}$,
   and $f : X[1] \to Y$, $f = 0$; and
4. truncation endofunctors $\tau_{\ge 0}$ and $\tau_{\le 0}$ with counit
   $\tau_{\ge 0} X \to X$ and unit $X \to \tau_{\le 0} X$.

The **heart** has object type

$$
\mathcal{C}^\heartsuit := \Sigma (X : \mathrm{Obj}(P)),\ \mathrm{IsConn}(X) \times \mathrm{IsCoconn}(X).
$$

Because morphisms between $(X, h_X)$ and $(Y, h_Y)$ in `heartCat1` are
*judgmentally* `preHom P X Y`, all associative, unital, and `AbGroup` bilinear
laws transfer immediately to `heartPreadditiveCat` without transport noise!
<!-- evidence:VOL1-CH3-TSTRUCTURE-ORTHOGONALITY -->

## 3.2 Degree-Shift Non-Collapse (`NC-14a` Part 2b)

Why can a non-zero object of $\mathcal{C}^\heartsuit$ never remain in
$\mathcal{C}^\heartsuit$ after shifting by $[1]$? Suppose $A \in \mathcal{C}^\heartsuit$
and $A[1] \in \mathcal{C}_{\le 0}$. Since $A \in \mathcal{C}_{\ge 0}$ and
$A[1] \in \mathcal{C}_{\le 0}$, Hom-orthogonality applied to the identity
morphism $\mathrm{id}_{A[1]} : A[1] \to A[1]$ forces

$$
\mathrm{id}_{A[1]} = 0_{A[1], A[1]}
$$

(`heart_susp_coconn_forces_susp_id_zero`). When suspension $[1]$ is faithful on
$h\mathcal{C}$ (in particular when $[1]$ is an equivalence on a `TriangulatedCat`),
$\mathrm{shiftMor}(\mathrm{id}_A) = \mathrm{id}_{A[1]} = 0 = \mathrm{shiftMor}(0_{A,A})$
implies $\mathrm{id}_A = 0_{A,A}$, and the pair of zero morphisms $A \leftrightarrows 0$
exhibits an explicit categorical isomorphism `Iso1 C A 0` (`heart_shifted_in_heart_iso_zero`).
Concretely, on the graded $\mathbb{F}_2$ shift model `gradedF2Susp`, the non-zero
heart object `aHeartObj := (true, false)` satisfies `aHeartObj_in_heart` while
`aHeartObj_susp_not_in_heart` refutes heart membership of `gradedF2Susp aHeartObj`
into `Empty`.
<!-- evidence:VOL1-CH3-NC14A-HEART-DEGREE-SHIFT -->

## 3.3 Theorem 1.2.1.11: `heartToAbelianCat` (`0` Axioms)

Given an `AdditiveCat` equipped with a t-structure, biproduct closure in
$\mathcal{C}^\heartsuit$, truncated kernels $\ker_{\heartsuit}(f) \simeq \tau_{\ge 0}\mathrm{fib}(f)$,
truncated cokernels $\mathrm{coker}_{\heartsuit}(f) \simeq \tau_{\le 0}\mathrm{cofib}(f)$,
and the Beilinson–Bernstein–Deligne octahedral comparison isomorphism
$\mathrm{Coim}_{\heartsuit}(f) \simeq \mathrm{Im}_{\heartsuit}(f)$ (`HeartBBDData`),
`HigherAlgebra.heartToAbelianCat` constructs an inhabitant of Volume 0's
`AbelianCat` (@vol0[chapter-31]):

$$
\mathtt{heartToAbelianCat} : \forall (\mathit{Add} : \mathsf{AdditiveCat})\ (\mathit{susp}\ \mathit{loop})\ (H : \mathsf{HeartBBDData}\ \mathit{Add}\ \mathit{susp}\ \mathit{loop}),\ \mathsf{AbelianCat}.
$$
<!-- evidence:VOL1-CH3-ABELIAN-HEART-THM -->

## 3.4 Inheriting Volume 0's Snake Lemma and Long Exact Sequence

Because `heartToAbelianCat` produces an inhabitant of Volume 0's exact
`AbelianCat` interface rather than a duplicate copy, five foundational theorems
from @vol0[chapter-31] apply immediately to $\mathcal{C}^\heartsuit$ with `0`
axioms:

| Inherited Heart Theorem (`HigherAlgebra.TStructureHeart`) | Volume 0 Owner (`Cat.Homology`) | Mathematical Consequence in $\mathcal{C}^\heartsuit$ |
| --- | --- | --- |
| `heart_kernel_incl_monic` | `Kernel.incl_monic` | Every truncated kernel inclusion $\ker_{\heartsuit}(f) \hookrightarrow u$ is categorically monic |
| `heart_cokernel_proj_epic` | `Cokernel.proj_epic` | Every truncated cokernel projection $v \twoheadrightarrow \mathrm{coker}_{\heartsuit}(f)$ is categorically epic |
| `heart_biproduct_eta` | `Biproduct.eta` | Every morphism into $u \oplus v$ decomposes uniquely as $i_1 \circ p_1 \circ h + i_2 \circ p_2 \circ h$ |
| `heart_coim_to_im_iso` | `AbelianCat` normality | Canonical isomorphism $\mathrm{Coim}_{\heartsuit}(f) \simeq \mathrm{Im}_{\heartsuit}(f)$ for every heart morphism $f$ |
| `heart_representable_snake_six_term_exact` | `Snake.six_term_exact` | Exactness of the 6-Term Snake sequence for composable $u \xrightarrow{a} v \xrightarrow{b} x \xrightarrow{c} d$ with $c \circ b \circ a = 0$ |
| `heart_z2_les_snake_agreement` | `LES.direct_delta_and_snake_agreement` | Total connecting homomorphism $\delta_n$ and positive-sign agreement with Snake $\partial$ on concrete $\mathbb{Z}/2\mathbb{Z}$ heart complexes |

<!-- evidence:VOL1-CH3-HEART-INHERITED-SNAKE-LES -->

## 3.5 Verified Literate `.en` Session

```en
import HigherAlgebra.TStructureHeart

def ch3AbelianHeart : AbelianCat :=
  HigherAlgebra.heartToAbelianCat
    HigherAlgebra.zeroAdditiveCat
    HigherAlgebra.zeroIdUnit
    HigherAlgebra.zeroIdUnit
    HigherAlgebra.zeroHeartBBDData

#check @HigherAlgebra.heart_coim_to_im_iso
#check @HigherAlgebra.heart_representable_snake_six_term_exact
#check @HigherAlgebra.heart_z2_les_snake_agreement
```

```en
theorem ch3ShiftedNonZeroExitsHeart :
    Prod
      (HigherAlgebra.gradedF2IsConn (HigherAlgebra.gradedF2Susp HigherAlgebra.aHeartObj))
      (HigherAlgebra.gradedF2IsCoconn (HigherAlgebra.gradedF2Susp HigherAlgebra.aHeartObj)) ->
    Empty :=
  HigherAlgebra.aHeartObj_susp_not_in_heart

#print axioms ch3AbelianHeart
#print axioms ch3ShiftedNonZeroExitsHeart
```

Attempting to place the suspended non-zero heart object `gradedF2Susp aHeartObj`
back inside $\mathcal{C}^\heartsuit$ is rejected by the trusted kernel:

```en invalid
-- NC-14a Part 2b: Suspending aHeartObj exits C_{<=0}, reducing gradedF2IsCoconn to Empty!
def badShiftedHeartMember :
    Prod
      (HigherAlgebra.gradedF2IsConn (HigherAlgebra.gradedF2Susp HigherAlgebra.aHeartObj))
      (HigherAlgebra.gradedF2IsCoconn (HigherAlgebra.gradedF2Susp HigherAlgebra.aHeartObj)) :=
  ((), ())
```
