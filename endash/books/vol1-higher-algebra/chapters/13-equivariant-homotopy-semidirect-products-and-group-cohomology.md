<a id="chapter-13"></a>

# 13. Equivariant Homotopy, Semidirect Products, and Group Cohomology

Building directly on Volume 0's constructive finite combinatorics, homomorphic permutation signs, and univalent loop groups (@vol0[chapter-33]), this chapter develops the bridge between Bezem–Buchholtz–Cagne–Dundas–Grayson *Symmetry* ([Bezem et al. 2025](#ref-symmetry-book), @symmetry[4.7], @symmetry[8.2], @symmetry[10.2]) and Jacob Lurie's *Higher Algebra* ([Lurie 2017](#ref-lurie-ha), @ha[2.4.2.1], @ha[5.2.6.10], @ha[6.1.6.3]) in `HigherAlgebra.EquivariantCohomology` (`0` postulated axioms):

1. **$\infty$-Groups and the Segal Pointed-Finite-Set Core $\mathrm{Aut}_{\mathcal{F}\mathrm{in}_*}(\langle n \rangle_*) \simeq \Sigma_n$** (@ha[2.4.2.1] / @kerodon[00UL] / @symmetry[4.7]);
2. **Homotopy Orbits $X_{hG} = \mathrm{colim}_{BG} X$ vs. Fixed Points $X^{hG} = \lim_{BG} X$**, establishing the universal adjunction triple $\mathrm{colim}_{BG} \dashv \mathrm{triv}_G \dashv \lim_{BG}$ (@ha[6.1.6.3] / @kerodon[02N0] / @cisinski[7.7]);
3. **The Equivariant Norm Map $\mathrm{Nm}_G : M_G \to M^G$**, contrasting Maschke's invertible averaging retraction when $|G| \in \mathrm{End}(M)^\times$ against **characteristic-$p$ norm vanishing and non-trivial Tate cohomology** $\widehat{H}^0(C_2; \mathbb{F}_2) \neq 0$ (**`NC-17b` Part 2**); and
4. **Semidirect Products $M \rtimes_\varphi G$ and First Group Cohomology $H^1(BG; M)$**, proving the section-derivation equivalence $Z^1(G, M) \simeq \mathrm{Sec}(M \rtimes_\varphi G \twoheadrightarrow G)$ (@ha[5.2.6.10] / @symmetry[8.2] / @stacks[01Z2]) and computing $H^1(C_2; \mathbb{F}_2) \cong \mathbb{F}_2 \neq 0$.

---

## 13.1 $\infty$-Groups, Pointed Finite Sets $\mathcal{F}\mathrm{in}_*$, and Equivariant Limits/Colimits

<!-- evidence:VOL1-CH13-INFGRP-SEGAL-ORBITS-FIXED -->

In univalent homotopy theory, an $\infty$-group (`InfinityGrp1`) is presented synthetically by a pointed connected groupoid $(BG, \mathrm{pt}_B)$ whose loop space $\Omega(BG, \mathrm{pt}_B) := (\mathrm{pt}_B =_{BG} \mathrm{pt}_B)$ (`infGrpLoops`) carries coherent group operations via path concatenation `infGrpMul` and reversal `infGrpInv`. Whenever $\Omega(BG, \mathrm{pt}_B)$ is 0-truncated (`IsSetGrpd`), `infGrpToGrp1` recovers an ordinary group `Grp1` (@vol0[chapter-33]).

In Lurie's operator category $\mathcal{F}\mathrm{in}_*$ of pointed finite sets (@ha[2.4.2.1], @kerodon[00UL], @mathlib[CategoryTheory.FinCategory.Basic]), the $n$-element pointed object is $\langle n \rangle_* := \mathrm{FinSum}(n + 1) = \mathsf{Unit} + \mathrm{FinSum}\,n$ with basepoint $\mathrm{inl}(*)$. Its pointed automorphism core (`PointedFinSetCore n`) consists of permutations $p : \mathrm{Perm}(\mathrm{FinSum}(n + 1))$ satisfying $p(\mathrm{inl}(*)) = \mathrm{inl}(*)$. Peeling the basepoint proves the Segal–symmetric-delooping core equivalence (@symmetry[4.7]):

$$
\mathrm{Aut}_{\mathcal{F}\mathrm{in}_*}(\langle n \rangle_*) \;\simeq\; \mathrm{Perm}(\mathrm{FinSum}\,n) \;\cong\; \Sigma_n
\qquad (\texttt{pointedFinSetCore\_equiv\_perm}).
$$

For a discrete group $G$ acting on a set $X$ (`aX : GAction1 G gG X`), the diagonal trivial-action functor $\mathrm{triv}_G : \mathsf{Set} \to G\text{-}\mathsf{Set}$ (@vol0[chapter-12], @cisinski[7.7]) admits both left and right adjoints:

- **Coinvariants / Homotopy Orbits** (`HomotopyOrbits0 G gG X aX := OrbitSet1 G gG X aX`, constructed via Volume 0's `Pushout` + `Trunc0` coequalizer @vol0[chapter-30]): `orbits_left_adjoint_triv` establishes

$$
(X_{hG} \to Z) \;\simeq\; \mathrm{Hom}_G(X, \mathrm{triv}_G(Z));
$$

- **Invariants / Homotopy Fixed Points** (`FixedPoints1 G gG X aX := Σ (x : X), ∀ g : G, g · x = x`, proved a set by `fixedPoints_isSet`): `fixed_right_adjoint_triv` establishes

$$
\mathrm{Hom}_G(\mathrm{triv}_G(Z), X) \;\simeq\; (Z \to X^{hG}).
$$

---

## 13.2 The Equivariant Norm Map $\mathrm{Nm}_G$, Maschke Splitting, and Characteristic-2 Tate Survival

<!-- evidence:VOL1-CH13-NORM-MASCHKE-AND-TATE-NC17B2 -->

Let $M$ be an abelian group (`AbGrp1 M`) equipped with an additive $G$-module action (`GModule1 G gG M abM`) for a finite group $G = \mathrm{FinSum}\,n$ (@ha[6.1.6.3], @kerodon[02N0], @symmetry[10.2], @mathlib[RepresentationTheory.GroupCohomology.Basic]). Using Volume 0's commutative monoid fold `finFold` (@vol0[chapter-33]), the **algebraic norm (trace/transfer) map** sums an element's $G$-orbit:

$$
\mathrm{Nm}_G(m) \;:=\; \sum_{g \in G} g \cdot m.
$$

Reindexing `finFold` along the left and right regular bijections `leftMulPerm h` ($g \mapsto hg$) and `rightMulPerm h` ($g \mapsto gh$) via `finFold_perm_invariant` proves both sides of norm invariance:

1. **Target Fixedness** (`normMap_fixed`): $h \cdot \mathrm{Nm}_G(m) = \sum_g (hg)\cdot m = \mathrm{Nm}_G(m)$, so $\mathrm{Nm}_G(m) \in M^G$;
2. **Source Coinvariance** (`normMap_coinvariant`): $\mathrm{Nm}_G(h \cdot m) = \sum_g (gh)\cdot m = \mathrm{Nm}_G(m)$, so $\mathrm{Nm}_G$ descends through the `Pushout`+`Trunc0` quotient to the canonical **norm comparison morphism**

$$
\overline{\mathrm{Nm}}_G : M_{hG} \longrightarrow M^G
\qquad (\texttt{normHomotopyOrbitsToFixed}).
$$

On fixed elements $x \in M^G$, $\mathrm{Nm}_G(x) = n \cdot x$ (`normMap_on_fixed_eq_natMul`). This yields a sharp arithmetic dichotomy:

- **Maschke Invertible-Order Splitting** (`norm_retraction_when_card_invertible`): whenever multiplication by $n = |G|$ admits an additive inverse/retraction $\mathrm{inv}_n : M \to M$ ($\mathrm{inv}_n(n \cdot x) = x$, i.e. $|G| \in R^\times$), the normalized average $\mathrm{av}_G(m) := \mathrm{inv}_n(\mathrm{Nm}_G(m))$ splits the inclusion $M^G \hookrightarrow M$ ($\mathrm{av}_G(x) = x$ on $M^G$), forcing $\overline{\mathrm{Nm}}_G$ to be surjective and zeroth Tate cohomology $\widehat{H}^0(G; M) := M^G / \mathrm{Im}(\mathrm{Nm}_G)$ to vanish;
- **Characteristic-$p$ Norm Vanishing & Tate Survival (`NC-17b` Part 2)**: when $G = C_2$ (`finSum2C2Grp1`) acts trivially on $M = \mathbb{F}_2$ (`boolF2AbGrp1`), $|C_2| = 2 = 0$ in $\mathbb{F}_2$! Consequently $\mathrm{Nm}_{C_2}(b) = b \oplus b = 0$ identically (`normMap_f2_c2_vanishes`), $\mathrm{Nm}_{C_2}$ misses $1 \in \mathbb{F}_2^{C_2} = \mathbb{F}_2$ (`normMap_f2_c2_not_surjective`), and `normMap_f2_c2_not_equiv` refutes invertibility of $\mathrm{Nm}_{C_2}$ into `Empty`, witnessing $\widehat{H}^0(C_2; \mathbb{F}_2) \cong \mathbb{F}_2 \neq 0$ (matching Chapter 9's two-sided Bar torsion $\mathrm{Tor}_1^{\mathbb{Z}[C_2]}(\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$, @ha[4.4.2.8]).

```en
import HigherAlgebra.EquivariantCohomology

-- Characteristic-2 norm vanishing on F_2 with C_2 action: Nm_{C_2}(b) = b ⊕ b = false!
theorem c2_norm_on_f2_zero (b : Bool) :
    HigherAlgebra.normMapC2F2 b = false :=
  HigherAlgebra.normMap_f2_c2_vanishes b

-- Consequently 1 (= true) is not in the image of Nm_{C_2} (Tate H^0(C_2; F_2) != 0):
theorem c2_norm_misses_true (b : Bool) (h : HigherAlgebra.normMapC2F2 b = true) : Empty :=
  HigherAlgebra.normMap_f2_c2_not_surjective (b, h)
```

---

## 13.3 Semidirect Products $M \rtimes_\varphi G$, Crossed Homomorphisms $Z^1(G, M)$, and $H^1(BG; M)$

<!-- evidence:VOL1-CH13-SEMIDIRECT-Z1-AND-H1 -->

Given a $G$-module $M$ (`modM : GModule1 G gG M abM`), the **semidirect product** $M \rtimes_\varphi G$ (`semidirectGrp1`, @symmetry[8.2], @stacks[01Z2], @mathlib[GroupTheory.SemidirectProduct]) endows $M \times G$ with twisted multiplication and inversion:

$$
(m_1, g_1) \cdot_\varphi (m_2, g_2) \;:=\; (m_1 + (g_1 \cdot m_2),\; g_1 g_2),
\qquad
(m, g)^{-1} \;:=\; (-g^{-1} \cdot m,\; g^{-1}),
$$

equipped with canonical projection homomorphism $\pi : M \rtimes_\varphi G \twoheadrightarrow G$ (`semidirectProjHom`) and trivial zero section $s_0(g) := (0, g)$ (`semidirectZeroSection`).

Any splitting homomorphic section $s : G \to M \rtimes_\varphi G$ satisfying $\pi \circ s = \mathrm{id}_G$ has the form $s(g) = (d(g), g)$, where $d : G \to M$ satisfies the **1-cocycle (crossed homomorphism / $G$-derivation) identity** (`CocycleZ1`, echoing Chapter 11's square-zero algebra derivations @ha[7.3.4.14]):

$$
d(g_1 g_2) \;=\; d(g_1) + g_1 \cdot d(g_2).
$$

In `HigherAlgebra.EquivariantCohomology`, we prove:

1. **Identity Normalization & Principal Coboundaries** (`cocycleZ1_at_one`, `coboundary_is_cocycle`): every 1-cocycle satisfies $d(1_G) = 0_M$, and for every $m_0 \in M$, the inner conjugation shift $d_{m_0}(g) := (g \cdot m_0) - m_0$ (`coboundaryFn`) lies in $Z^1(G, M)$ ($B^1(G, M) \subseteq Z^1(G, M)$);
2. **Semidirect Section Classification Theorem** (`z1_equiv_semidirect_sections`, @ha[5.2.6.10], @symmetry[8.2], @stacks[01Z2]):

$$
Z^1(G, M) \;\simeq\; \mathrm{Sec}\!\left(M \rtimes_\varphi G \xrightarrow{\;\pi\;} G\right),
$$

with round-trip homotopies proved by `cocycleZ1_ext` and `grpHom_ext`;
3. **Non-Trivial First Cohomology $H^1(C_2; \mathbb{F}_2) \cong \mathbb{F}_2 \neq 0$ (`NC-17b` Part 2)**: for trivial $C_2$-action on $\mathbb{F}_2$, every coboundary vanishes identically (`trivC2F2_coboundary_vanishes`: $(g \cdot m_0) \oplus m_0 = m_0 \oplus m_0 = 0$), whereas the identity map $\mathrm{id}_{\mathsf{Bool}} \in Z^1(C_2, \mathbb{F}_2)$ evaluates to $\mathrm{true}$ on the generator, proving `idCocycleC2F2_not_coboundary` and establishing the full classification equivalence $Z^1(C_2, \mathbb{F}_2) \simeq \mathsf{Bool}$ (`h1_c2_f2_classification_equiv`);

### What does evaluation at the basepoint forget?

`ConnectedInfinityGrp` adds 0-connectedness to a pointed delooping.
For a disconnected two-point base, families can agree at the chosen point
and differ over the other (`boolDisconnected_families_ne`). Even over a
connected base, retaining only the map at the basepoint loses information.
The two maps from the constant unit family to the constant circle family
send $(b,*)$ to $b$ and to the basepoint, respectively. They agree there by
reflexivity (`familyMaps_forget_same_rfl`). A path between them would
contract the circle loop (`familyMaps_varying_ne_constant`).
Their mapping space is equivalent to the free loop space of the circle.

The family `circleBoolTwistFamily` makes this distinction visible in the
existence of sections. Its fibre at the basepoint is Boolean, and transport
around the loop flips the Boolean value by `uaBoolFlip`. A section would
supply a fixed point of negation (`circleBoolTwist_no_global_section`).


```en
-- Non-trivial 1-cocycle id_Bool in Z^1(C_2, F_2) cannot be a coboundary (H^1(C_2; F_2) != 0):
theorem c2_id_cocycle_not_coboundary
    (hCob : HigherAlgebra.IsCoboundaryB1 Bool Bool GroupTheory.boolC2Grp1
      HigherAlgebra.boolF2AbGrp1 HigherAlgebra.trivBoolC2F2Mod HigherAlgebra.idCocycleC2F2) :
    Empty :=
  HigherAlgebra.idCocycleC2F2_not_coboundary hCob

-- Complete classification Z^1(C_2, F_2) ≃ Bool:
def c2_h1_equiv_bool := HigherAlgebra.h1_c2_f2_classification_equiv
```

```en invalid
import HigherAlgebra.EquivariantCohomology

-- NC-17b (Part 2): Forged claim that Nm_{C_2}(true) = true on F_2 is rejected by typechecking!
theorem bogus_c2_norm_true : HigherAlgebra.normMapC2F2 true = true := rfl
```
