<a id="chapter-2"></a>

# Chapter 2. Stable Categories, Exact Functors, and the Triangulated Homotopy Category $h\mathcal{C}$

In Chapter 1 of *Higher Algebra* ([Lurie 2017](#ref-lurie-ha), §§1.1.1–1.1.4), a
pointed $\infty$-category $\mathcal{C}$ with finite limits and colimits is
**stable** when suspension $\Sigma : \mathcal{C} \to \mathcal{C}$ and loop
$\Omega : \mathcal{C} \to \mathcal{C}$ are mutually inverse equivalences—or
equivalently, when squares are pullbacks if and only if they are pushouts. Even
though $\mathcal{C}$ itself is homotopy-coherent rather than additive in the
strict 1-categorical sense, passing to its homotopy category $h\mathcal{C}$
produces an honest **Verdier triangulated category** ([Verdier 1996](#ref-verdier)),
and finite-limit-preserving functors become **exact functors**.

This chapter studies selected constructions related to §§1.1.1–1.1.4
across `Cat.StableExt`, `HigherAlgebra.ExactFunctors`, and
`HigherAlgebra.Triangulated`, grounded on Volume 0's categorical and additive
foundations (@vol0[chapter-2], @vol0[chapter-8], @vol0[chapter-10],
@vol0[chapter-11], @vol0[chapter-12], @vol0[chapter-26], @vol0[chapter-30],
@vol0[chapter-31]).

> **Alignment Box 2.1 — Stable $\infty$-Categories, Exact Functors, & Triangulated $h\mathcal{C}$ (@ha[1.1.1.9] / @kerodon[006P], @ha[1.1.3.6] / @kerodon[017R], @ha[1.1.4.1] / @kerodon[0180]).**
>
> - **Classical Simplicial Approach (*Higher Algebra* §§1.1.1–1.1.4):** Stability
>   is formulated on quasicategories via 2-by-2 pushout/pullback pasting
>   rectangles of simplicial horns; the abelian group law on $\pi_0\mathrm{Map}_{\mathcal{C}}(X, Y)$
>   and the octahedral axiom (TR4) on $h\mathcal{C}$ are extracted by choosing
>   horn fillers.
> - **Synthetic `endash` Formulation (`Cat.StableExt`, `HigherAlgebra.ExactFunctors`, `HigherAlgebra.Triangulated`, `0` axioms):**
>   `StableExt.StableCat` takes the mapping spaces, zero maps, shift
>   operations and their comparison data as inputs. A separate triangle
>   record supplies the arrows and two zero composites. Eckmann–Hilton commutativity on $\Omega^2$ (@vol0[chapter-8])
>   transports along univalence of $\mathrm{Map}_{\mathcal{C}}(X, Y) \simeq \Omega^2\,\mathrm{Map}_{\mathcal{C}}(X, \Sigma^2 Y)$
>   to equip $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$ directly with Volume 0's
>   `AbGroup` structure (@vol0[chapter-31]). `TriangulatedCat` then refines
>   Volume 0's `PreadditiveCat` with TR1–TR4.
> - **Anti-Collapse Soundness Guards (`NC-13b` Part 1 & `NC-14a` Part 2a):**
>   1. `StableExt.pointed_grpd_not_stable` rules out a uniform
>      choice of the loop-suspension equivalence on pointed spaces.
>   2. `HigherAlgebra.constTrue_fails_triangle_preservation` proves that a
>      non-zero-preserving pointed endofunctor fails exact-triangle preservation
>      into `Empty`.

## 2.1 Synthetic Stable Categories and Non-Stability of $\mathsf{PointedGrpd}$

Which parts of stability are inputs? In the record used here a reader
supplies the objects, mapping spaces, composition, a distinguished zero,
zero maps, the loop and suspension operations, their comparison data
and the laws of composition (@ha[1.1.1.9], @kerodon[006P]). For arbitrary
pointed spaces even a uniform choice of the comparison $X \simeq
\Omega\Sigma X$ fails. At the pointed two-element type the loop space
of the suspension has integer components.

> **Formal status — checked.** `StableExt.StableCat` gives the data type
> and `StableExt.pointed_grpd_not_stable` gives the obstruction.
<!-- evidence:VOL1-CH2-STABLE-CAT-NONSTABLE-GRPD -->

Consider the additional data of a diagram
$$
X \xrightarrow{f} Y \xrightarrow{g} Z \xrightarrow{h} X[1]
$$
with equations $gf=0$ and $hg=0$. For $u:W\to X$, associativity
and the zero law give $g(fu)=(gf)u=0$. On components this says
$g_* f_*[u]=[0]$ in $\mathrm{Ext}^0(W,Z)$. In particular the image
lies in the kernel (@ha[1.1.2.8], @kerodon[017D]).

> **Formal status — checked.** `StableExt.ExactTriangle` supplies
> the two equations. `StableExt.exact_triangle_ext0_comp_zero`
> proves the displayed equality on components.
<!-- evidence:VOL1-CH2-ADJACENT-ZERO -->

For a map $f:A\to B$ of small types, the cofiber $1\sqcup_A B$
has a pointed map to $\Sigma A$. Send the extra point to the north
pole, every point of $B$ to the south pole and the gluing path at
$a$ to the meridian at $a$.

> **Formal status — checked.** Pushout recursion defines this map in
> `Spectra.cofiber_puppe_to_susp`.
<!-- evidence:VOL1-CH2-PUPPE-MAP -->

The reverse inclusion needs additional information. Already for
abelian groups, $0\to\mathbb Z\to0$ has zero composite and the
middle kernel contains $1$, outside the image. This example tests
the implication between these two conditions on a sequence.

> **Research boundary.** To obtain exactness from a distinguished
> triangle, identify $\mathrm{Map}(W,X)$ with the fiber over zero
> of $g_*$ compatibly with $f_*$. Then prove the reverse inclusion
> after passage to components. The separate Puppe map supplies no
> such comparison for an arbitrary input diagram.
<!-- evidence:VOL1-CH2-EXACTNESS-COMPARISON -->

## 2.2 Additive Homotopy Enrichment and Graded $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$

For any $X, Y \in \mathcal{C}$ and $n : \mathbb{Z}$, we define the graded
extension group (@ha[1.1.2.14], @kerodon[017G]) by

$$
\mathrm{Ext}^n_{\mathcal{C}}(X, Y) := \pi_0\,\mathrm{Map}_{\mathcal{C}}(X, Y[n]).
$$

Because $\mathrm{Map}_{\mathcal{C}}(X, Y[n]) \simeq \Omega^2\,\mathrm{Map}_{\mathcal{C}}(X, Y[n+2])$,
double-loop Eckmann–Hilton commutativity endows $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$
with a canonical `0`-axiom `AbGroup` structure (`StableExt.homAbGroup` and
`StableExt.extAbGroup`) and identifies $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$ with
$\pi_{-n}\,\mathrm{map}_{\mathcal{C}}(X, Y)$ of the mapping $\Omega$-spectrum
(`StableExt.ext_equiv_pi_neg_map_spectrum`).
<!-- evidence:VOL1-CH2-ABGROUP-EXT-ENRICHMENT -->

## 2.3 Exact Functors (`HigherAlgebra.ExactFunctors`)

In `stdlib/en/HigherAlgebra/ExactFunctors.en`, an **exact functor**
$F : \mathsf{ExactFunctor}(\mathcal{C}, \mathcal{D})$ (@ha[1.1.4.1],
@kerodon[0180]) preserves identities, composition, zero objects
$F(0_{\mathcal{C}}) = 0_{\mathcal{D}}$, zero morphisms, suspension
$F(X[1]) = (FX)[1]$, and exact triangles, and induces graded maps on
$\mathrm{Ext}^z_{\mathcal{C}}(X, Y)$. Using `.en` `calc` chains, we prove:

- `HigherAlgebra.idExactFunctor` and `HigherAlgebra.compExactFunctor` (`0`-axiom
  identity and associative composition of exact functors); and
- `HigherAlgebra.exactFunctor_preserves_ext_add` and
  `HigherAlgebra.exactFunctor_preserves_ext_zero`, proving that induced maps on
  preadditive homotopy categories preserve `AbGroup` addition and zero morphisms.
<!-- evidence:VOL1-CH2-EXACT-FUNCTORS -->

To verify that `ExactFunctor` is non-vacuous and genuinely rejects non-additive
maps (`NC-14a` Part 2a), `ExactFunctors.en` constructs a concrete $\mathbb{Z}/2\mathbb{Z}$-pointed
category on $\mathrm{Bool}$ (`0 := false`, `1 := true`) and proves that the
constant endofunctor `constTrueEndofunctor` fails both zero-object preservation
(`constTrue_not_zero_preserving`) and exact-triangle annihilation
(`constTrue_fails_triangle_preservation : IsExactBoolEndofunctor constTrueEndofunctor -> Empty`).
<!-- evidence:VOL1-CH2-NC14A-NONEXACT-REFUTATION -->

## 2.4 Triangle Rotation, Octahedral Composition, and Verdier Triangulated $h\mathcal{C}$

The file `stdlib/en/HigherAlgebra/Triangulated.en` separates
two questions. Given `TriangleRotationData` or
`OctahedralCofiberData`, one can prove vanishing for the
specified composites (@ha[1.1.2.10], @kerodon[017F]).
The structure `TriangulatedCat` lists the data to be supplied
over a preadditive category (@ha[1.1.3.6], @kerodon[017R],
@vol0[chapter-31]). Constructing all those fields for an
arbitrary stable input would require a further theorem.

| Verdier Axiom | `TriangulatedCat` Field | Mathematical Content |
| --- | --- | --- |
| Shift $[1], [-1]$ | `shiftObj`, `loopObj`, `shiftMor` | Additive suspension and loop endofunctors preserving `id` and `0` |
| **TR1** | `tr1Identity`, `tr1Cofiber` | Identity triangles $X \xrightarrow{\mathrm{id}} X \to 0 \to X[1]$ and cofiber completion of every $f : X \to Y$ |
| **TR2** | `tr2Rotate` | Signed forward rotation $(X \xrightarrow{f} Y \xrightarrow{g} Z \xrightarrow{h} X[1]) \mapsto (Y \xrightarrow{g} Z \xrightarrow{h} X[1] \xrightarrow{-f[1]} Y[1])$ |
| **TR3** | `tr3Fill` | Commuting square $(u, v)$ between distinguished triangles extends to $w : Z \to Z'$ |
| **TR4** | `tr4Octahedral` | Composable $X \xrightarrow{f} Y \xrightarrow{g} Z$ induce a distinguished cofiber triangle $C_f \to C_{g \circ f} \to C_g \to C_f[1]$ |

From these axioms alone, `triangulated_hom_comp_zero` proves representable
cohomological annihilation $g \circ (f \circ \alpha) = 0$ for every test morphism
$\alpha : W \to X$, and `triangulated_rotated_boundary_zero` applies **TR2** to
prove $(-f[1]) \circ h = 0$ with `0` axioms.
<!-- evidence:VOL1-CH2-ROTATION-AND-TRIANGULATED-HC -->

## 2.5 Verified Literate `.en` Session

```en
import HigherAlgebra.Triangulated

def ch2ComposedIdExact (C : StableExt.StableCat) : HigherAlgebra.ExactFunctor C C :=
  HigherAlgebra.compExactFunctor C C C
    (HigherAlgebra.idExactFunctor C)
    (HigherAlgebra.idExactFunctor C)

#check @StableExt.homAbGroup
#check @HigherAlgebra.exactFunctor_preserves_ext_add
#check @HigherAlgebra.triangulated_hom_comp_zero
#check @HigherAlgebra.triangulated_rotated_boundary_zero
```

```en
theorem ch2ConstTrueFailsExactness :
    HigherAlgebra.IsExactBoolEndofunctor HigherAlgebra.constTrueEndofunctor -> Empty :=
  HigherAlgebra.constTrue_fails_triangle_preservation

#print axioms ch2ComposedIdExact
#print axioms ch2ConstTrueFailsExactness
```

Attempting to certify `constTrueEndofunctor` as exact fails closed in the
kernel:

```en invalid
-- NC-14a Part 2a: constTrueEndofunctor maps false |-> true != false!
def badConstTrueExact : HigherAlgebra.IsExactBoolEndofunctor HigherAlgebra.constTrueEndofunctor :=
  (rfl, fun _ _ _ _ _ h => h)
```
