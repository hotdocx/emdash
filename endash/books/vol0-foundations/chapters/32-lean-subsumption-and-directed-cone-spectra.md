<a id="chapter-32"></a>

# 32. Classical Subsumption And Exploratory Directed Cone Spectra

A foundational type theory for higher mathematics faces two opposite tests at
once. Looking *downward*, it must subsume ordinary functional programming and
inductive set-level mathematics without forcing the author to pay a syntactic
or computational tax for unused higher cells. Looking *upward*, it must allow
genuinely new directed invariants—constructions that collapse if one naively
identifies directed arrows with invertible paths—to be formulated, tested
against negative controls, and computed with `0` axioms.

This chapter uses two examples. Chapter 33 then studies finite
enumeration and symmetry.

1. **Two-Act Classical Subsumption (`Init.Data.List` & `Cat.ListBridge`):**
   A selection of list operations familiar from Lean 4 is defined in Endash as
   ordinary set-level inductive mathematics, and then lifts seamlessly into the
   directed categorical world by identifying the free monoid `List Unit` with
   the endomorphism monoid $\operatorname{Hom}_{\mathsf{WalkingEnd}}(*, *)$ and
   dependent `Sigma`-tuples; and
2. **Exploratory Directed Cone Spectra (`Cat.DirectedSpectra`):**
   Starting from marked-arrow categories $\mathsf{Cat}^{\langle\to\rangle}$, we
   prove the marked Cone–Coslice adjunction $L_1 \dashv R_1$, demonstrate why
   naive groupoidification of bare directed cones collapses to trivial
   cohomology ($H^1(\mathrm{Cone}(\mathrm{Bool}); \mathbb{Z}) \simeq 0$), and
   prove that **relative cone-pair cofibers** preserve directed suspension data
   to yield $H^1(\mathrm{Cone}(\mathrm{Bool}), \mathrm{Bool}; \mathbb{Z}) \simeq \mathbb{Z}$.

<a id="chapter-32-1"></a>

## 32.1 Two-Act Classical Subsumption: Lean 4 `Init.Data.List` And `ListCat(C)`

In **Act I**, `Init.Data.List` develops operations and proofs
for polymorphic lists. Examples include `List.reverse_reverse`,
tail-recursive length and append, map, filter, folds and
`List.Sublist.trans`. List induction works on type-valued
motives. It requires no category structure on the type of
entries. This is a development of list mathematics in Endash,
with no assumption of an embedding of another proof assistant.

In **Act II**, `Cat.ListBridge` connects classical lists directly to Volume 0's
central directed HIT $W = \mathsf{WalkingEnd}$. The free monoid on one
generator is `List Unit`, with carrier equivalence
`List.unitEquivNat : List Unit ≃ Nat` sending a list of `()` tokens to its
length and inverse `List.replicate n ()`. Composing with Theorem 8.1
($\operatorname{Hom}_W(*, *) \simeq \mathbb{N}$) yields the **monoid-preserving
bridge**

$$
\mathsf{toListUnit} : \operatorname{Hom}_{W}(*, *) \stackrel{\sim}{\longrightarrow} \mathsf{List}(\mathsf{Unit}),
\qquad
\mathsf{toListUnit}(q \circ p) = \mathsf{toListUnit}(q) \mathbin{+\!\!+} \mathsf{toListUnit}(p),
\tag{32.1}
$$

together with the dependent length-indexed equivalence
$\mathsf{List}(\alpha) \simeq \sum_{n:\mathbb{N}} \mathsf{Tuple}(\alpha, n)$
(`List.sigmaTupleEquiv`). More generally, for any category $C$, composable paths
of arrows in $C$ organize into the free-category list bridge $\mathsf{ListCat}(C)$
without conflating free formal words with internal composition in $C$.

<!-- evidence:LEAN-LIST-SUBSUMPTION-BRIDGE -->

> **Formal status — checked.** `LEAN-LIST-SUBSUMPTION-BRIDGE`.
> `List.Sublist.trans` is an induction example. `WalkingEnd.power_add`,
> `WalkingEnd.encode_comp`, `WalkingEnd.homEquivListUnit` and
> `WalkingEnd.toListUnit_comp` give the bridge with multiplication.
> `List.sigmaTupleEquiv` gives the separate tuple presentation.

<a id="chapter-32-2"></a>

## 32.2 Marked Categories And The Directed Cone–Coslice Adjunction ($L_1 \dashv R_1$)

In classical pointed homotopy theory (developed systematically in **Volume I,
Chapter 1**), reduced suspension $\Sigma_* X$ and loop spaces $\Omega_* Y$ form
an adjunction $\Sigma_* \dashv \Omega_*$ on pointed spaces $\mathsf{Grpd}_*$.
What happens when we replace spaces by **directed categories** and topological
cones by the **directed join** $\mathbf{1} \star C$ of Chapter 17?

Here a marking records a distinguished object for a cone
construction. No closure condition on transformations is
encoded by this word.

A crucial obstruction appears immediately if one omits markings. On bare
pointed categories $(C, c_0)$, the left cone $(\mathbf{1} \star C, \mathrm{north})$
has a canonical meridian arrow $\chi_{\mathrm{north}, c} : \mathrm{north} \to \iota_R(c)$
for every $c : C$, including $\chi_{\mathrm{north}, c_0} : \mathrm{north} \to \iota_R(c_0)$.
However, in a general pointed category without a marked base arrow, an
unmarked cone apex is *not* initial (`DirectedSpectra.naive_unmarked_cone_not_initial`),
and the generating meridian of the walking arrow is strictly non-invertible
(`DirectedSpectra.marked_walking_arrow_seg_not_iso`).

To retain the meridian structure canonically, `Cat.DirectedSpectra` introduces:

- $\mathsf{Cat}_+$: pointed 1-categories $(X, x_0)$; and
- $\mathsf{Cat}^{\langle\to\rangle}$: **marked-arrow 1-categories**
  $(Y, y_0, y_1, m : y_0 \to_Y y_1)$ equipped with a distinguished directed
  meridian arrow $m$.

Define the **marked directed cone functor**
$L_1 : \mathsf{Cat}_+ \to \mathsf{Cat}^{\langle\to\rangle}$ and the **marked
coslice right adjoint** $R_1 : \mathsf{Cat}^{\langle\to\rangle} \to \mathsf{Cat}_+$
by

$$
L_1(X, x_0) := \bigl(\mathbf{1} \star X,\; \mathrm{north},\; \iota_R(x_0),\; \chi_{\mathrm{north}, x_0}\bigr),
\qquad
R_1(Y, y_0, y_1, m) := \bigl((y_0 \downarrow Y),\; (y_1, m)\bigr).
\tag{32.2}
$$

A marked morphism $L_1(X, x_0) \to (Y, y_0, y_1, m)$ sends $\mathrm{north} \mapsto y_0$,
sends $x_0 \mapsto y_1$, sends the distinguished meridian $\chi_{\mathrm{north}, x_0}$
to $m$, and sends every object $x : X$ together with $\chi_{\mathrm{north}, x}$
to an object $(F(x), \mu_x : y_0 \to F(x))$ of the coslice $(y_0 \downarrow Y)$
respecting the basepoint $(y_1, m)$. By the universal property of `JoinCat`,
this establishes the `0`-axiom adjunction equivalence

$$
\operatorname{Hom}_{\mathsf{Cat}^{\langle\to\rangle}}\!\bigl(L_1(X, x_0), (Y, y_0, y_1, m)\bigr)
\;\simeq\;
\operatorname{Hom}_{\mathsf{Cat}_+}\!\bigl((X, x_0), R_1(Y, y_0, y_1, m)\bigr).
\tag{32.3}
$$

Moreover, taking the homotopy fiber of the diagonal coslice projection at a
groupoidal target recovers the classical based loop space
(`DirectedSpectra.diagonal_coslice_fiber_equiv_loop`).

<!-- evidence:DIRECTED-MARKED-CONE-COSLICE -->

> **Formal status — checked.** Evidence `DIRECTED-MARKED-CONE-COSLICE`.
> `DirectedSpectra.marked_cone_coslice_adj_equiv`,
> `DirectedSpectra.diagonal_coslice_fiber_equiv_loop`,
> `DirectedSpectra.naive_unmarked_cone_not_initial`, and
> `DirectedSpectra.marked_walking_arrow_seg_not_iso` establish the `0`-axiom
> marked Cone–Coslice adjunction $L_1 \dashv R_1$ and its directed soundness
> guards.

<a id="chapter-32-3"></a>

## 32.3 Bare-Cone Collapse Versus Relative Cone-Pair Cohomology

How do we extract non-vanishing generalized cohomology (using the spectrum
cohomology $E^n(T)$ of `HoTT.Spectra`) from a directed cone $\mathbf{1} \star X$?

If we apply Chapter 27's free groupoidification directly to the **bare cone**
$\mathbf{1} \star X$, every meridian $\chi_{\mathrm{north}, x} : \mathrm{north} \to \iota_R(x)$
becomes an *invertible* path in $\mathsf{Groupoidify}(\mathbf{1} \star X)$,
contracting the entire space onto $\mathrm{north}$:

$$
\mathsf{Groupoidify}(\mathbf{1} \star X) \;\simeq\; \mathbf{1},
\qquad
\widetilde{H}^1\bigl(\mathsf{Groupoidify}(\mathbf{1} \star \mathsf{Bool}); \mathbb{Z}\bigr) \;\simeq\; 0.
\tag{32.4}
$$

This collapse is proved formally in `endash` (`DirectedSpectra.bare_cone_groupoidify_equiv_unit`
and `DirectedSpectra.bare_cone_bool_h1_equiv_unit`, negative control `NC-13b`):
erasing directionality on the bare cone destroys the base $X$.

By contrast, retaining the **relative cone pair**—the base inclusion
$\iota_R : X \hookrightarrow \mathbf{1} \star X$—and taking the homotopy
cofiber (`Pushout` along $X \to \mathbf{1}$) after groupoidification recovers
the reduced suspension $\Sigma(\mathsf{Groupoidify}(X))$! On the discrete
two-point category $X = \mathsf{Bool} = S^0$, the relative cone-pair cofiber is
equivalent to the Circle $S^1$, so its first integral cohomology is $\mathbb{Z}$:

$$
\operatorname{Cofiber}\!\bigl(\mathsf{Groupoidify}(\mathsf{Bool}) \to \mathsf{Groupoidify}(\mathbf{1} \star \mathsf{Bool})\bigr)
\;\simeq\; S^1,
\qquad
H^1(\mathrm{Cone}(\mathsf{Bool}), \mathsf{Bool}; \mathbb{Z}) \;\simeq\; \mathbb{Z}.
\tag{32.5}
$$

Finally, `DirectedSpectra.bare_vs_relative_cone_bool_h1_neq` refutes any
equivalence between the bare-cone cohomology (`Unit`) and the relative
cone-pair cohomology (`Int`), demonstrating with `0` axioms that relative pair
data are essential when passing from directed cones to stable cohomology.

<!-- evidence:DIRECTED-RELATIVE-CONE-COHOMOLOGY -->

> **Formal status — checked (exploratory directed-spectra slice).** Evidence
> `DIRECTED-RELATIVE-CONE-COHOMOLOGY`. `DirectedSpectra.bare_cone_groupoidify_equiv_unit`,
> `DirectedSpectra.bare_cone_bool_h1_equiv_unit`,
> `DirectedSpectra.relative_cone_cofiber_equiv_susp`,
> `DirectedSpectra.relative_cone_bool_cofiber_equiv_circle`,
> `DirectedSpectra.relative_cone_bool_h1_equiv_int`, and
> `DirectedSpectra.bare_vs_relative_cone_bool_h1_neq` verify both bare-cone
> collapse and non-vanishing relative cone-pair cohomology with `0` axioms.
> Higher Stabilization towers $L_n \dashv R_n$ for $n \ge 2$ remain an open
> research direction.

<a id="chapter-32-4"></a>

## 32.4 Handoff From Volume 0 To Volume I (*Higher Algebra*)

The following constructions recur in Volume I. Its theorems have
their own hypotheses, in particular on the supplied stable and
abelian structures.

- **Pointed Homotopy & HITs (Chapters 1, 26, 30):** `Grpd(u)`, `Circle`
  ($\pi_1(S^1) \simeq \mathbb{Z}$), `Pushout(f, g)`, and set truncation
  `Trunc0(X)` underpin pointed wedge/smash products ($X \vee Y$, $X \wedge Y$,
  $\Sigma_* X \simeq_* S^1 \wedge X$) and $\Omega$-spectra $\mathsf{Sp}$ in
  Volume I, Chapter 1;
- **Directed Categories & Adjunctions (Chapters 2, 9–17):** `StrictCat(u)`,
  Došen adjunctions, pullbacks, and pushouts underpin synthetic stable
  $\infty$-categories (`HA 1.1.1.9`), exact functors (`HA 1.1.4.1`), and
  triangulated homotopy categories $h\mathcal{C}$ (`HA 1.1.2.14` / `1.1.3.6`)
  in Volume I, Chapter 2;
- **Abelian Categories, Snake Lemma, & LES (Chapter 31):** Volume 0's
  `AbelianCat`, 6-Term Snake Lemma, and Long Exact Sequence become the **exact
  target interface** of Lurie's **Abelian Heart Theorem (`HA 1.2.1.11`)** in
  Volume I, Chapter 3, where the heart $\mathcal{C}^\heartsuit = \mathcal{C}_{\ge 0} \cap \mathcal{C}_{\le 0}$
  of any t-structure on a stable category is proved to instantiate `AbelianCat`
  directly; and
- **LCF-Certified `BigInt` CAS (Chapter 31):** SNF, Gröbner bases, and syzygies
  power Massey exact couples, certified UCSS/AHSS spectral sequences, and
  multiplicative graded `Ext` Yoneda-product algebras in Volume I, Chapters 4–5.
