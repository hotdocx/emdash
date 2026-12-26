<a id="chapter-1"></a>

# Chapter 1. Pointed Spaces, Wedge & Smash Products, and $\Omega$-Spectra

Classical algebraic topology begins stabilization by adjoining basepoints,
collapsing axes to form wedge sums and smash products, and assembling pointed
mapping equivalences $\Sigma_* \dashv \Omega_*$ into $\Omega$-spectra
([Lurie 2017](#ref-lurie-ha), §1.4.2 & §4.8.2). In `endash`, these constructions
take place natively inside the univalent groupoid universe `Grpd(0)` equipped
with the kernel `Pushout` and `Trunc0` higher inductive types introduced in
@vol0[chapter-26] and @vol0[chapter-30] (complementing the directed cone–coslice
comparison of @vol0[chapter-32]).

> **Alignment Box 1.1 — Pointed Homotopy & Smash Products (@ha[4.8.2.11] / @kerodon[01B2] and @ha[1.4.2.1] / @kerodon[0070]).**
>
> - **Classical Simplicial Approach (*Higher Algebra* §1.4.2, §4.8.2):** Pointed
>   spaces $\mathcal{S}_* = \mathcal{S}_{\Delta^0/}$ are coslice quasicategories
>   over Kan complexes; smash products are constructed via Day convolution or
>   homotopy cofibers in model categories, and $\Omega$-spectra are homotopy
>   limits along $\mathbb{Z}$-indexed diagrams.
> - **Synthetic `endash` Formulation (`HoTT.Spectra` & `HigherAlgebra.SmashProduct`, `0` axioms):**
>   A pointed space is a dependent pair $X_* = (X : \mathsf{Grpd}(0), x_0 : X)$.
>   Pointed maps $(f, p_f)$ carry explicit basepoint preservation paths
>   $p_f : f(x_0) = y_0$. Both `Pushout(f, g)` and `Trunc0(X)` satisfy
>   judgmental point $\beta$-reduction by `refl`, while path constructors reduce
>   coherently under `eqAp` without collapsing higher homotopy (`NC-13a`:
>   $\neg\mathrm{IsSetGrpd}(\Sigma \mathrm{Bool})$ and
>   $\neg\mathrm{IsGroupoidGrpd}(\Sigma S^1)$).
> - **Anti-Collapse Soundness Guard (`NC-14b` Part 1):** Unpointed Cartesian
>   product and pointed smash product are strictly separated on the pointed
>   0-sphere $S^0_* = (\mathrm{Bool}, \mathrm{false})$:
>   $(S^0 \times S^0 \simeq S^0_* \wedge S^0_*) \to \mathsf{Empty}$.

## 1.1 Pointed Groupoids, Disjoint Basepoints, and $\Sigma_* \dashv \Omega_*$

A pointed groupoid $X_* : \mathsf{PointedGrpd}$ consists of a carrier
$X : \mathsf{Grpd}(0)$ and a distinguished point $x_0 : X$. Adding a disjoint
basepoint to an unpointed space $T : \mathsf{Grpd}(0)$ produces

$$
T_+ := (T + \mathbf{1},\ \mathrm{inr}(\star)),
$$

which is left adjoint to the forgetful functor $\mathrm{Forget}_* : \mathsf{PointedGrpd} \to \mathsf{Grpd}(0)$:

$$
\mathrm{Map}_*(T_+, Y_*) \simeq (T \longrightarrow Y).
$$

Given $X_* = (X, x_0)$, its reduced suspension $\Sigma_* X_*$ is the homotopy
pushout of $\mathbf{1} \leftarrow X \to \mathbf{1}$ pointed at $\mathrm{north}$,
and its loop space is $\Omega_* Y_* := (y_0 =_Y y_0,\ \mathrm{refl}_{y_0})$.
Using judgmental `Pushout` point computation together with univalence (`ua` /
`coe`), `Spectra.susp_loop_adj_equiv` establishes the pointed suspension–loop
adjunction

$$
\mathrm{Map}_*(\Sigma_* X_*, Y_*) \simeq \mathrm{Map}_*(X_*, \Omega_* Y_*)
$$

alongside the canonical circle identification $S^1 \simeq \Sigma(\mathrm{Bool})$.
<!-- evidence:VOL1-CH1-PUSHOUT-SUSP-LOOP -->

## 1.2 Pointed Wedge $X_* \vee Y_*$, Smash Product $X_* \wedge Y_*$, and the Smash–Mapping Adjunction

For pointed groupoids $X_* = (X, x_0)$ and $Y_* = (Y, y_0)$, the **pointed wedge
sum** glues the two basepoints together along a pushout over $\mathbf{1}$:

$$
X_* \vee Y_* := \mathrm{Pushout}\bigl(X \xleftarrow{\ x_0\ } \mathbf{1} \xrightarrow{\ y_0\ } Y\bigr),
$$

pointed at $\mathrm{inl}(x_0)$. In `HoTT.Spectra`, `Smash.wedge_universal_equiv`
proves that $X_* \vee Y_*$ is the homotopy coproduct in $\mathsf{PointedGrpd}$:

$$
\mathrm{Map}_*(X_* \vee Y_*, Z_*) \simeq \mathrm{Map}_*(X_*, Z_*) \times \mathrm{Map}_*(Y_*, Z_*).
$$

Mapping $X_* \vee Y_*$ into the Cartesian product $X \times Y$ via the axial
inclusion $\iota_{X,Y}(\mathrm{inl}(x)) = (x, y_0)$, $\iota_{X,Y}(\mathrm{inr}(y)) = (x_0, y)$,
with glue path $\mathrm{refl}_{(x_0, y_0)}$, we define the **smash product** as
the homotopy cofiber:

$$
X_* \wedge Y_* := \mathrm{Cofiber}(\iota_{X,Y} : X_* \vee Y_* \longrightarrow X \times Y)
= \mathrm{Pushout}\bigl(\mathbf{1} \longleftarrow X_* \vee Y_* \xrightarrow{\ \iota_{X,Y}\ } X \times Y\bigr).
$$

Equipping pointed maps with the constant basepoint map yields the internal
pointed mapping space $\mathrm{Map}_*^\bullet(Y_*, Z_*)$. In
`Smash.s0_smash_unit_equiv`, `Smash.smash_comm_equiv`, and
`Smash.smash_map_adj_equiv` (@ha[4.8.2.11], @kerodon[01B2]), we prove with
`0` axioms:

1. **Left Unit:** $S^0_* \wedge X_* \simeq_* X_*$, where $S^0_* = (\mathrm{Bool}, \mathrm{false})$
   collapses the $\mathrm{false}$ copy of $X$ to the basepoint while keeping the
   $\mathrm{true}$ copy intact;
2. **Symmetry:** $X_* \wedge Y_* \simeq_* Y_* \wedge X_*$; and
3. **Smash–Mapping Adjunction:**
   $$
   \mathrm{Map}_*(X_* \wedge Y_*, Z_*) \simeq \mathrm{Map}_*\bigl(X_*,\ \mathrm{Map}_*^\bullet(Y_*, Z_*)\bigr).
   $$
<!-- evidence:VOL1-CH1-WEDGE-SMASH-ADJ -->

## 1.3 Circle-Smash Suspension $\Sigma_* X_* \simeq_* S^1_* \wedge X_*$ and Basepoint Non-Collapse

Specializing $X_* = S^1_* = (\mathrm{Circle}, \mathrm{base})$ in the
smash–mapping adjunction and combining with $\mathrm{Map}_*(S^1_*, W_*) \simeq \Omega_* W_*$
and $\Sigma_* \dashv \Omega_*$ produces a natural family of equivalences across
every pointed target $Z_*$:

$$
\mathrm{Map}_*(S^1_* \wedge X_*, Z_*)
\simeq \mathrm{Map}_*\bigl(S^1_*,\ \mathrm{Map}_*^\bullet(X_*, Z_*)\bigr)
\simeq \Omega_*\,\mathrm{Map}_*^\bullet(X_*, Z_*)
\simeq \mathrm{Map}_*(X_*, \Omega_* Z_*)
\simeq \mathrm{Map}_*(\Sigma_* X_*, Z_*).
$$

Evaluating this natural equivalence at the identity pointed map on $\Sigma_* X_*$
and $S^1_* \wedge X_*$ (Pointed Yoneda) yields the canonical `0`-axiom pointed
equivalence `Smash.susp_equiv_circle_smash`:

$$
\Sigma_* X_* \simeq_* S^1_* \wedge X_*.
$$
<!-- evidence:VOL1-CH1-SUSP-CIRCLE-SMASH -->

Crucially, `Smash.s0_prod_not_equiv_s0_smash` (`NC-14b` Part 1) proves that
basepoint quotienting in $X_* \wedge Y_*$ is genuinely non-trivial: while the
unpointed product $\mathrm{Bool} \times \mathrm{Bool}$ has four distinct points,
$S^0_* \wedge S^0_* \simeq_* S^0_*$ has two, refuting any equivalence
$(\mathrm{Bool} \times \mathrm{Bool} \simeq S^0_* \wedge S^0_*) \to \mathsf{Empty}$
by constructive pigeonhole case analysis.
<!-- evidence:VOL1-CH1-NC14B-BASEPOINT-NONCOLLAPSE -->

## 1.4 $\Omega$-Spectra $\mathsf{Sp}$ and Generalized Cohomology $E^n(T)$

An **$\Omega$-spectrum** $E \in \mathsf{Sp}$ (@ha[1.4.2.1], @kerodon[0070])
consists of pointed spaces $(E_n)_{n : \mathbb{N}}$ together with pointed
bonding equivalences $E_n \simeq_* \Omega_* E_{n+1}$. Shifting $E$ by $n$ gives
$\Sigma^n E$, and for any unpointed space $T : \mathsf{Grpd}(0)$, its
generalized $E$-cohomology is represented both by spectrum-level maps out of the
suspension prespectrum $\Sigma^\infty T_+$ and by negative homotopy groups of
the mapping $\Omega$-spectrum $\mathrm{map}_{\mathsf{Sp}}(\Sigma^\infty T_+, E)$:

$$
E^n(T)
:= \pi_0\,\mathrm{Map}_*(T_+, E_n)
\simeq [\Sigma^\infty T_+, \Sigma^n E]_{\mathsf{Sp}}
\simeq \pi_{-n}\,\mathrm{map}_{\mathsf{Sp}}(\Sigma^\infty T_+, E).
$$

Instantiating $E = H\mathbb{Z}$ with the Eilenberg–MacLane spaces $K(\mathbb{Z}, 0) = \mathbb{Z}$
and $K(\mathbb{Z}, 1) = S^1$ (@vol0[chapter-26]) evaluates cohomology on the
point $\mathbf{1}$, the 0-sphere $S^0$, and the circle $S^1$:

| Space $T$ | $H^0(T; \mathbb{Z})$ | $H^1(T; \mathbb{Z})$ | Verified `HoTT.Spectra` Witness |
| --- | --- | --- | --- |
| $\mathbf{1}$ | $\mathbb{Z}$ | $\mathbf{1}$ | `Spectra.h0_unit_equiv_int`, `Spectra.h1_unit_equiv_unit` |
| $S^0 = \mathrm{Bool}$ | $\mathbb{Z} \times \mathbb{Z}$ | $\mathbf{1}$ | `Spectra.h0_s0_equiv_int_prod` |
| $S^1 = \mathrm{Circle}$ | $\mathbb{Z}$ | $\mathbb{Z}$ | `Spectra.h0_circle_equiv_int`, `Spectra.h1_circle_equiv_int` |

<!-- evidence:VOL1-CH1-OMEGA-SPECTRA-COHOMOLOGY -->

## 1.5 Verified Literate `.en` Session

The literate `.en` blocks below verify the unit law $S^0_* \wedge S^1_* \simeq_* S^1_*$,
the circle-smash suspension $\Sigma_* S^1_* \simeq_* S^1_* \wedge S^1_*$, and
the `NC-14b` product-vs-smash non-collapse guard with `0` axioms:

```en
import HigherAlgebra.SmashProduct

def ch1S0UnitOnCircle :
    Smash.PointedEquiv (Smash.SmashPointed Smash.S0Pointed Smash.PointedCircle) Smash.PointedCircle :=
  HigherAlgebra.s0SmashUnit Smash.PointedCircle

def ch1SuspCircleSmash :
    Smash.PointedEquiv
      (Spectra.SuspPointed Smash.PointedCircle)
      (Smash.SmashPointed Smash.PointedCircle Smash.PointedCircle) :=
  HigherAlgebra.suspEquivCircleSmash Smash.PointedCircle

#check @HigherAlgebra.smashMapAdjunction
#check @Spectra.cohomology_equiv_pi_neg_map_spectrum
```

Building cumulatively on the definitions above, we verify `0`-axiom purity across
every witness:

```en
theorem ch1NoProdSmashCollapse
    (h : Smash.InverseData (Prod Bool Bool) (Smash.Smash Smash.S0Pointed Smash.S0Pointed)) : Empty :=
  HigherAlgebra.s0_prod_not_equiv_s0_smash h

#print axioms ch1S0UnitOnCircle
#print axioms ch1SuspCircleSmash
#print axioms ch1NoProdSmashCollapse
```

Attempting to conflate the unpointed product $\mathrm{Bool} \times \mathrm{Bool}$
with the pointed smash product $S^0_* \wedge S^0_*$ by reflexivity is
deterministically rejected by the kernel:

```en invalid
-- NC-14b: Unpointed product and pointed smash product are distinct types!
def forgedS0Collapse : Prod Bool Bool = Smash.Smash Smash.S0Pointed Smash.S0Pointed := rfl
```
