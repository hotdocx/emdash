<a id="chapter-7"></a>

# Chapter 7. Symmetric Monoidal Categories, Day Convolution, and Monoidal Spectra

To speak of commutative ring spectra, module categories, or relative tensor
products in *Higher Algebra* Chapters 2–4 and Chapter 7, one first needs
symmetric monoidal closed categories (@ha[2.1.3.1] / @kerodon[0086] / @stacks[0FFK])
and **Day convolution** (@ha[2.2.6.2] / @kerodon[01B8]), which lifts a monoidal
structure on a small indexing category $(\mathcal{C}, \otimes, \mathbb{I})$ to
presheaf and spectrum functor categories via coends (@vol0[chapter-13],
@vol0[chapter-16], @vol0[chapter-17]).

In this chapter we informalize `CategoryTheory.MonoidalDay` and
`HigherAlgebra.SymmetricMonoidalSpectra`. We study the
**sphere prespectrum** $\mathbb{S} := \Sigma^\infty S^0_*$ and specified
pairings of prespectra (@ha[7.1.1.5] / @kerodon[01C0]).

Here the change of input in a tensor really is a directed action.
We can therefore ask what it does to a dependent arrow or a
surface before evaluating on any chosen elements. Keep this
strict example separate from a pair of prespectra with supplied
bond comparisons. Specifying a coherent pairing does not by
itself construct a symmetric monoidal category of all spectra.

> **Alignment Box 7.1 — Multi-Source Synthesis: Symmetric Monoidal Categories, Day Convolution, & $\mathsf{Sp}^\otimes$ (@ha[2.1.3.1], @ha[2.2.6.2], @ha[7.1.1.5] / @kerodon[01B8] / @stacks[0FFK] / @cisinski[9.5] / @mathlib[CategoryTheory.Monoidal.DayConvolution]).**
>
> - **Classical Operadic Approach (*Higher Algebra* §2.1, §2.2.6, & §7.1.1):**
>   Lurie encodes symmetric monoidal $\infty$-categories as coCartesian
>   fibrations $\mathcal{C}^\otimes \to \mathrm{Fin}_*$ satisfying Segal
>   equivalences, obtains Day convolution by operadic Left Kan extension, and
>   stabilizes pointed spaces to build $\mathsf{Sp}^\otimes$ with unit $\mathbb{S}$.
> - **Synthetic `endash` Formulation (`CategoryTheory.MonoidalDay`, `HigherAlgebra.SymmetricMonoidalSpectra`, `0` axioms):**
>   1. `MonoidalCat1`, `BraidedMonoidalCat1`, `SymmetricMonoidalCat1`, and
>      `ClosedMonoidalCat1` package tensor bifunctors, associators, unitors,
>      symmetric braidings ($\beta_{Y,X} \circ \beta_{X,Y} = \mathrm{id}$), and
>      internal Hom adjunctions $\mathrm{Hom}(X \otimes Y, Z) \simeq \mathrm{Hom}(X, [Y, Z])$;
>   2. `DayConvObj` constructs $(F \circledast G)(d)$ directly from Volume 0's
>      `CoendSet` (`Pushout` + `Trunc0`), proving the universal bilinear
>      correspondence `dayConv_universal_equiv` and the Day internal Hom
>      adjunction `day_bilinear_equiv_internal_hom` without `Classical.choice`;
>   3. `SpherePrespectrum` defines $\mathbb{S}_n := \Sigma^n_* S^0_*$ ($\mathbb{S}_0 \equiv S^0_*$,
>      $\mathbb{S}_1 \simeq_* S^1_*$), proving left/right smash unit
>      equivalences, levelwise smash symmetry, bidegree Day smash–mapping
>      adjunction, and 0th-space corepresentability $\mathrm{Map}_*(S^0_*, E_0) \simeq U(E_0)$.
> - **Anti-Collapse Soundness Control (`NC-15b` Part 1):**
>   Strict endofunctor composition $([\mathrm{Bool}, \mathrm{Bool}], \circ, \mathrm{id})$
>   inhabits `MonoidalCat1` (`EndoBoolMonoidalCat1`), while
>   `endoBoolMonoidal_not_braided` and `endoBoolMonoidal_not_symmetric` prove
>   that $\mathrm{const}_{\mathrm{false}} \circ \mathrm{const}_{\mathrm{true}} \neq \mathrm{const}_{\mathrm{true}} \circ \mathrm{const}_{\mathrm{false}}$
>   blocks any braiding or symmetry into `Empty`!

## 7.1 Monoidal, Braided, Symmetric, and Closed Monoidal Categories

Over `ProdCat1 C D`, `MonoidalCat1` (@ha[2.1.3.1], @stacks[0FFK],
@mathlib[CategoryTheory.Monoidal.Category]) equips a 1-category $\mathcal{C}$
with a tensor functor $\otimes : \mathcal{C} \times \mathcal{C} \to \mathcal{C}$,
unit $\mathbb{I}$, natural associator $\alpha_{X,Y,Z} : (X \otimes Y) \otimes Z \cong X \otimes (Y \otimes Z)$
satisfying Mac Lane's pentagon, and left/right unitors $\lambda_X, \rho_X$
satisfying the triangle identity.

- **`BraidedMonoidalCat1` & `SymmetricMonoidalCat1`:** add a natural braiding
  $\beta_{X,Y} : X \otimes Y \cong Y \otimes X$ and the involution law
  $\beta_{Y,X} \circ \beta_{X,Y} = \mathrm{id}_{X \otimes Y}$ (witnessed
  non-vacuously on `BoolSymmetricMonoidalCat1` where `prodSwap_bool_nonidentity`
  proves $\mathrm{swap}(\mathrm{true}, \mathrm{false}) \neq (\mathrm{true}, \mathrm{false})$);
- **`ClosedMonoidalCat1`:** equips each $Y$ with an internal Hom functor
  $[Y, -]$ and natural currying equivalence
  $\mathrm{Hom}_{\mathcal{C}}(X \otimes Y, Z) \simeq \mathrm{Hom}_{\mathcal{C}}(X, [Y, Z])$;
- **`NC-15b` Part 1 (`endoBoolMonoidal_not_braided`):** proves that strict
  monoidal categories are strictly more general than braided or symmetric
  monoidal categories.
<!-- evidence:VOL1-CH7-SYMMETRIC-CLOSED-MONOIDAL -->

### What Multiplication Does To A Dependent Movement

There is a small example of functorial variation before any coend
enters. Let $C$ be the category of endofunctors of a strict category
$B$ with Cartesian transformations. Fix $h$ and write $M_h$ for
multiplication with $h$ as the first input. A point in the family
$C(f,-)$ at $x$ is an arrow $a:f\to x$. Given $p:x\to y$ and a
point $b:f\to y$, a directed movement also specifies a cell
$s:pa\Rightarrow b$.

We can feed this movement into multiplication at once. Alternatively,
apply the Hom action of $M_h$ at $f,y$ to $s$. The resulting cell
has source $M_h(p)M_h(a)$ and target $M_h(b)$. The two constructions
agree by computation. This is the dependence on the arrow in
@vol0[chapter-2] applied to an operation of higher algebra.

```en
import HigherAlgebra.TensorMovement

#check AlgebraAction.tensorIndex
#check AlgebraAction.tensorMovement
#print axioms AlgebraAction.tensorAction
#print axioms AlgebraAction.tensorTotal
```

<!-- evidence:VOL1-TENSOR-MOVEMENT -->

> **Formal status — checked.** `VOL1-TENSOR-MOVEMENT`. This computation
> concerns the specified endofunctor category. We still need a separate
> universal property to define convolution.

## 7.2 Day Convolution and Internal Hom via Synthetic Coends

Let $\mathcal{C}$ be a monoidal 1-category and $F, G : \mathcal{C} \to \mathsf{Set}$
be copresheaves. Using Volume 0's synthetic coend `CoendSet` (@vol0[chapter-13],
@vol0[chapter-16]), **Day convolution** (@ha[2.2.6.2], @kerodon[01B8],
@stacks[05R8], @cisinski[9.5]) is defined at $d \in \mathcal{C}$ by

$$
(F \circledast G)(d)
\;:=\;
\int^{(x, y) : \mathcal{C} \times \mathcal{C}}
F(x) \times G(y) \times \mathrm{Hom}_{\mathcal{C}}(x \otimes y,\, d).
$$

In `CategoryTheory.MonoidalDay`:

1. **`dayConv_universal_equiv`** proves that set-maps $(F \circledast G)(d) \to S$
   are naturally equivalent to families $\phi_{x,y} : F(x) \times G(y) \times \mathcal{C}(x \otimes y, d) \to S$
   dinatural in $(x, y)$;
2. **`DayUnitCopsh` & `dayLeftUnitIntro`** identify the corepresentable unit
   $\mathcal{C}(\mathbb{I}, -)$ and construct the unit introduction
   $\mathcal{C}(\mathbb{I}, x) \times F(y) \to F(\mathbb{I} \otimes y)$;
3. **`day_bilinear_equiv_internal_hom`** constructs the Day internal Hom
   $[G, H]_{\mathrm{Day}}(x) := \forall y,\; G(y) \to H(x \otimes y)$ and proves
   the universal bilinear currying equivalence
   $\mathrm{DayBilinear}(F, G, H) \simeq \mathrm{Nat}(F, [G, H]_{\mathrm{Day}})$.
<!-- evidence:VOL1-CH7-DAY-CONVOLUTION-INTERNAL-HOM -->

## 7.3 The Sphere Prespectrum $\mathbb{S}$ and Symmetric Monoidal Smash on Spectra

Combining Chapter 1's pointed smash product (`HoTT.Spectra` / `Smash.*`,
@ha[4.8.2.11]) with Day bidegree pairing yields the symmetric monoidal building
blocks of spectra (@ha[7.1.1.5], @kerodon[01C0]):

- **Sphere Prespectrum (`SpherePrespectrum`):** $\mathbb{S}_0 \equiv S^0_*$
  (`spherePrespectrum_level0_eq`) and $\mathbb{S}_1 = \Sigma_* S^0_* \simeq S^1$
  (`spherePrespectrum_level1_equiv_circle`, @vol0[chapter-26]);
- **Left & Right Smash Unit Laws:** `sphere_left_smash_unit_equiv`
  ($\mathbb{S}_0 \wedge E_n \simeq_* E_n$) and `sphere_right_smash_unit_equiv`
  ($E_n \wedge \mathbb{S}_0 \simeq_* E_n$);
- **Graded Symmetry & Bidegree Day Adjunction:** `prespectrum_graded_smash_symm`
  ($E_p \wedge F_q \simeq_* F_q \wedge E_p$) and `day_spectrum_bidegree_adj_equiv`:

$$
\mathrm{Map}_*(E_p \wedge F_q,\, G_{p+q})
\;\simeq\;
\mathrm{Map}_*\bigl(E_p,\, \mathrm{Map}_*(F_q, G_{p+q})\bigr),
$$

  together with `sphere_spectrum_corepresents_zeroth_space`
  ($\mathrm{Map}_*(S^0_*, E_0) \simeq \mathrm{fst}(E_0)$).

A `DaySpectrumPairing` specifies one pointed map in every bidegree.
`CoherentDaySpectrumPairing` adds a chosen left suspension assembly and a
pointwise homotopy comparing its composite with $\sigma_G \circ \Sigma_*\mu_{p,q}$.
The terminal prespectrum supplies an example. For the sphere,
`sphereLeftUnitSuspBondMap` gives the first suspension composite.
A full two-sided coherent smash product would require further laws.

### Pointed finite sets and inert projections

In `HigherAlgebra.PointedFinSetOperadCore`, the pointed set of arity $n$
is the sum of one basepoint and $n$ ordinary elements. An inert map has
exactly one preimage for each ordinary target element. An active map sends
only the basepoint to the basepoint. Thus the fold from arity two to one
is active and fails the inert test (`activeFold2To1_not_isInert`).

For a pointed map $f$, retain precisely the ordinary elements with ordinary
images. This gives the intermediate arity in `factorFinStar` and factors
$f$ as inert followed by active. The intermediate arity is unique and the
comparison is unique up to the specified commuting triangle
(`finStarFactorization_mediating_unique`). The inert projections give the
Segal map. Its invertibility is a condition on an indexed family.
`finStarProductSegalEquiv` proves the product formula for powers of a space.

<!-- evidence:VOL1-CH7-SPHERE-SPECTRUM-DAY-SMASH -->

## 7.4 Verified Literate `.en` Session

```en
import CategoryTheory.MonoidalDay
import HigherAlgebra.SymmetricMonoidalSpectra

#check CategoryTheory.dayConv_universal_equiv
#check CategoryTheory.day_bilinear_equiv_internal_hom
#check HigherAlgebra.SpherePrespectrum
#check HigherAlgebra.sphere_left_smash_unit_equiv
#check HigherAlgebra.day_spectrum_bidegree_adj_equiv
#print axioms HigherAlgebra.day_spectrum_bidegree_adj_equiv
```

Attempting to equip endofunctor composition $([\mathrm{Bool}, \mathrm{Bool}], \circ, \mathrm{id})$
with strict commutativity fails closed in the kernel (`NC-15b` Part 1):

```en invalid
-- NC-15b Part 1: constFalse ∘ constTrue != constTrue ∘ constFalse in [Bool, Bool]!
theorem badEndoBraiding :
    CategoryTheory.endoComp CategoryTheory.endoConstFalse CategoryTheory.endoConstTrue =
    CategoryTheory.endoComp CategoryTheory.endoConstTrue CategoryTheory.endoConstFalse := rfl
```
