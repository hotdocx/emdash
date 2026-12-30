<a id="chapter-11"></a>

# Chapter 11. Derivations, Square-Zero Extensions, the Cotangent Complex, and Étale Rigidity

Chapter 7 of Lurie's *Higher Algebra* ([Lurie 2017](#ref-lurie-ha), §§7.3–7.5)
and Illusie's *Complexe cotangent et déformations* ([Illusie 1971](#ref-illusie))
replace ad-hoc generator-and-relation calculus for commutative algebras by a
single universal principle: **infinitesimal deformations are governed by the
relative cotangent complex $\mathbb{L}_{B/A}$**. At the discrete / 0-truncated
level, $\pi_0(\mathbb{L}_{B/A}) \simeq \Omega^1_{B/A}$ is the module of **Kähler
differentials** corepresenting $A$-derivations via **trivial square-zero
extensions** $B \oplus M$ (@ha[7.3.4.14] / @kerodon[01CK] / @stacks[00RO]),
transitivity and conormal sequences (@ha[7.3.3.5] / @kerodon[01CL] / @stacks[00S2])
compute relative differentials across towers $A \to B \to C$, square-zero lifts
form a torsor under $\mathrm{Der}_A(B, I)$ with obstruction in degree 1
(@ha[7.4.1.26] / @kerodon[01CM] / @stacks[08P5]), and **étale algebras** have
vanishing cotangent complex $\mathbb{L}_{B/A} \simeq 0$—forcing unique lifting
across nilpotent square-zero thickenings (@ha[7.5.1.1] / @kerodon[01D2] /
@stacks[00U0])!

This chapter informalizes `HigherAlgebra.CotangentDeformation` and
`HigherAlgebra.EtaleInvariance` (`0` axioms), building on Volume 0's commutative
rings and Zariski localizations (@vol0[chapter-21], @vol0[chapter-22]).

> **Alignment Box 11.1 — Multi-Source Synthesis: Square-Zero Corepresentability, Cotangent Deformation Torsors, & Étale Lifting (@ha[7.3.3.5], @ha[7.3.4.14], @ha[7.4.1.26], @ha[7.5.1.1] / @kerodon[01CK] / @kerodon[01D2] / @stacks[00RO] / @stacks[08P5] / @stacks[00U0] / @mathlib[RingTheory.Derivation.Basic] / @mathlib[Algebra.FormallyEtale]).**
>
> - **Classical Simplicial-Resolution & $\infty$-Operadic Approach ([Illusie 1971](#ref-illusie), *Higher Algebra* §§7.3–7.5, [Stacks](#ref-stacks) `08P5` & `00U0`):**
>   In $\mathrm{CAlg}_A$, stabilization of the overcategory $\mathrm{CAlg}_{A//B}$
>   identifies $\mathrm{Sp}(\mathrm{CAlg}_{A//B}) \simeq \mathrm{Mod}_B$ via the
>   trivial square-zero functor $M \mapsto B \oplus M$, defining $\mathbb{L}_{B/A}$
>   as the left adjoint of $B \oplus -$. Square-zero extensions $0 \to I \to \tilde{A} \to A_0 \to 0$
>   are classified by derivations $A_0 \to B \oplus I[1]$, and étale morphisms
>   lift uniquely across connective Postnikov towers because $\mathbb{L}_{B/A} \simeq 0$.
> - **Constructive Synthetic Realization in `endash` (`CotangentDeformation.en` & `EtaleInvariance.en`, `0` axioms):**
>   1. **Trivial Square-Zero Algebra & Section Equivalence (`TrivSqZeroExt1 B M`, `derivation_equiv_sqZero_section`):**
>      Constructs the commutative ring $B \oplus M$ with multiplication
>      $(b_1, m_1)(b_2, m_2) = (b_1 b_2,\; b_1 \cdot m_2 + b_2 \cdot m_1)$,
>      proves square-zero ideal annihilation $(0, m_1)(0, m_2) = (0, 0)$
>      (`sqZero_ideal_mul_zero`), and gives inverse data under the set
>      hypotheses of Section 11.1
>      $$
>      \mathrm{Der}_A(B, M) \;\simeq\; \mathrm{Hom}_{\mathrm{CAlg}_{A//B}}(B, B \oplus M) \;\simeq\; \mathrm{Hom}_B(\Omega^1_{B/A}, M);
>      $$
>   2. **Transitivity, Conormal $I^2$-Vanishing, & Deformation Torsors (`transitivity_derivation_kernel_equiv`, `conormal_derivation_vanishes_on_I_sq`, `sqZeroLift_act_by_derivation`):**
>      Proves exactness of $0 \to \mathrm{Der}_B(C, M) \to \mathrm{Der}_A(C, M) \to \mathrm{Der}_A(B, f_* M)$,
>      proves that every derivation into a $B/I$-module annihilates $I^2$, and
>      proves that adding $d \in \mathrm{Der}_A(B, I)$ to any square-zero algebra
>      lift $\tilde{\varphi} : B \to \tilde{C}$ preserves full multiplicativity
>      via $(d b_1) \cdot (d b_2) \in I^2 = 0$;
>   3. **Constructive Hensel Étale Lifting Promoting `@ha[7.5.1.1]` (`f2Etale_is_formally_unramified`, `etale_f2_sqZero_lifting_equiv`):**
>      Proves that every derivation on the separable idempotent algebra
>      $\mathbb{F}_2 \times \mathbb{F}_2$ vanishes identically ($D(x) = D(x^2) = 2x D(x) = 0$)
>      and constructs the explicit **Hensel square-zero lifting equivalence**
>      $$
>      \mathrm{Hom}_{\mathbb{F}_2\text{-}\mathrm{Alg}}(\mathbb{F}_2 \times \mathbb{F}_2,\; \mathbb{F}_2[t]/(t^3))
>      \;\simeq\;
>      \mathrm{Hom}_{\mathbb{F}_2\text{-}\mathrm{Alg}}(\mathbb{F}_2 \times \mathbb{F}_2,\; \mathbb{F}_2[t]/(t^2))!
>      $$
> - **Obstructed Singular Deformation Guard (`NC-16b` Part 2):**
>   In stark contrast to étale $\mathbb{F}_2 \times \mathbb{F}_2$, the singular
>   dual-numbers algebra $B = \mathbb{F}_2[x]/(x^2)$ admits **no** algebra lift
>   of $\mathrm{id} : \mathbb{F}_2[x]/(x^2) \to \mathbb{F}_2[t]/(t^2)$ ($x \mapsto t$)
>   across $\mathbb{F}_2[t]/(t^3) \twoheadrightarrow \mathbb{F}_2[t]/(t^2)$:
>   for *every* candidate $t^2$-coefficient $c \in \mathbb{F}_2$,
>   $(t + c t^2)^2 = t^2 + 2 c t^3 + c^2 t^4 = t^2 \neq 0$ in $\mathbb{F}_2[t]/(t^3)$
>   (`singular_dualNumbers_sqZero_lift_obstructed`)!

## 11.1 Derivations, Trivial Square-Zero Extensions $B \oplus M$, and $\Omega^1_{B/A}$

Given a commutative ring map $\sigma : A \to B$ (`CommRingHom1 A B`) and a
$B$-module $M$ (`RMod1 B`), an **$A$-derivation** (`Derivation1 A B str M`,
@ha[7.3.4.14] / @kerodon[01CK] / @stacks[00RO] / @mathlib[Algebra.DualNumber])
is an additive map $d : B \to M$ vanishing on $\sigma(A)$ and satisfying the
Leibniz rule:

$$
d(b_1 b_2) \;=\; b_1 \cdot d(b_2) + b_2 \cdot d(b_1),
\qquad
d(\sigma(a)) = 0.
$$

Assume the carriers of $B$ and $M$ are sets. This matters
when identifying two sections after comparing their values.
Equipping $B \times M$ with the infinitesimal multiplication
$(b_1, m_1)(b_2, m_2) := (b_1 b_2,\; b_1 \cdot m_2 + b_2 \cdot m_1)$ defines the
commutative ring `TrivSqZeroExt1 B M` ($B \oplus M$). Sending $d \mapsto (b \mapsto (b, d(b)))$
identifies $A$-derivations bijectively with $A$-algebra sections of the first
projection $B \oplus M \twoheadrightarrow B$ (`derivation_equiv_sqZero_section`),
and composing with a universal Kähler differential module $(\Omega^1_{B/A}, d_{\mathrm{univ}})$
(`KaehlerDiffUniversal1`) gives `kaehler_hom_equiv_sqZero_section`.
<!-- evidence:VOL1-CH11-DERIVATIONS-SQZERO-KAEHLER -->

## 11.2 Cotangent Transitivity, Conormal $I^2$-Vanishing, and the Deformation Torsor

For a composite $A \xrightarrow{\sigma} B \xrightarrow{f} C$ and a $C$-module
$M$, restricting derivations along $f$ sits in the exact **cotangent
transitivity sequence** (@ha[7.3.3.5] / @kerodon[01CL] / @stacks[00S2] /
@mathlib[RingTheory.Kaehler.CotangentComplex]):

$$
0 \longrightarrow \mathrm{Der}_B(C, M) \longrightarrow \mathrm{Der}_A(C, M) \xrightarrow{f^*} \mathrm{Der}_A(B, f_* M),
$$

whose kernel equivalence $\ker(f^*) \simeq \mathrm{Der}_B(C, M)$ is proved in
`transitivity_derivation_kernel_equiv`. Moreover, when $I \subseteq R$ acts by
zero on $M$ (so $M$ is an $(R/I)$-module), the Leibniz rule on $x, y \in I$
gives $d(xy) = x \cdot d(y) + y \cdot d(x) = 0 + 0 = 0$, proving
`conormal_derivation_vanishes_on_I_sq` and inducing the classical **conormal
map** $I/I^2 \to B \otimes_R \Omega^1_{R/A}$.

For a general **square-zero extension** (`SqZeroExt1`, @ha[7.4.1.26] /
@kerodon[01CM] / @stacks[08P5] / @mathlib[RingTheory.Extension.Cotangent.Basic])
$0 \to I \xrightarrow{\iota} \tilde{C} \xrightarrow{p} C \to 0$ with $I^2 = 0$,
`sqZeroLift_act_by_derivation` proves that translating any $A$-algebra lift
$\tilde{\varphi} : B \to \tilde{C}$ of $\varphi : B \to C$ by $\iota \circ d$
($d \in \mathrm{Der}_A(B, \varphi_* I)$) yields another valid $A$-algebra lift
$\tilde{\varphi} + \iota \circ d$: the quadratic cross-term
$\iota(d b_1) \cdot \iota(d b_2)$ vanishes because $I^2 = 0$!
<!-- evidence:VOL1-CH11-TRANSITIVITY-CONORMAL-TORSOR -->

## 11.3 Étale Square-Zero Lifting Invariance (`@ha[7.5.1.1]`) vs. Dual-Numbers Obstruction (`NC-16b` Part 2)

Compare the square-zero thickening $p : \mathbb{F}_2[t]/(t^3) \twoheadrightarrow \mathbb{F}_2[t]/(t^2)$
(kernel $I = (t^2)/(t^3) \cong \mathbb{F}_2$, $I^2 = (t^4)/(t^3) = 0$) on our
two benchmark rank-2 $\mathbb{F}_2$-algebras:

1. **Separable Étale $B_{\mathrm{et}} = \mathbb{F}_2 \times \mathbb{F}_2$ (@ha[7.5.1.1] / @kerodon[01D2] / @stacks[00U0]):**
   Every element $x \in \mathbb{F}_2 \times \mathbb{F}_2$ satisfies $x^2 = x$,
   forcing $D(x) = 0$ (`f2Etale_is_formally_unramified`) and rigidifying
   idempotent images inside both $\mathbb{F}_2[t]/(t^2)$ and $\mathbb{F}_2[t]/(t^3)$
   to have zero $t$- and $t^2$-components (`f2Trunc3_idempotent_nilpotent_zero`).
   Consequently, `etale_f2_sqZero_lifting_equiv` proves that post-composition
   with $\mathbb{F}_2[t]/(t^3) \twoheadrightarrow \mathbb{F}_2[t]/(t^2)$ is a
   map with inverse `henselLiftEtaleHom`. The two inverse laws
   in `≃ᵢ` identify the lift of each algebra map uniquely.
2. **Singular Dual Numbers $B_{\mathrm{dual}} = \mathbb{F}_2[x]/(x^2)$ (`NC-16b` Part 2):**
   Consider the identity map $\varphi_0 : \mathbb{F}_2[x]/(x^2) \to \mathbb{F}_2[t]/(t^2)$
   sending $x \mapsto t$. Any lift $\tilde{\varphi} : \mathbb{F}_2[x]/(x^2) \to \mathbb{F}_2[t]/(t^3)$
   over $\varphi_0$ must send $x \mapsto t + c t^2$ for some $c \in \mathbb{F}_2$;
   yet $\tilde{\varphi}(x^2) = \tilde{\varphi}(0) = 0$ whereas
   $(t + c t^2)^2 = t^2 \neq 0$ in $\mathbb{F}_2[t]/(t^3)$! Thus
   `singular_dualNumbers_sqZero_lift_obstructed` refutes the existence of a lift
   into `Empty`, witnessing a non-zero deformation obstruction class in
   $\mathrm{Ext}^1_B(\mathbb{L}_{B/\mathbb{F}_2}, I)$!
<!-- evidence:VOL1-CH11-ETALE-LIFTING-AND-NC16B2 -->

## 11.4 Verified Literate `.en` Session

```en
import HigherAlgebra.EtaleInvariance

#check HigherAlgebra.TrivSqZeroExt1
#check HigherAlgebra.derivation_equiv_sqZero_section
#check HigherAlgebra.kaehler_hom_equiv_sqZero_section
#check HigherAlgebra.transitivity_derivation_kernel_equiv
#check HigherAlgebra.conormal_derivation_vanishes_on_I_sq
#check HigherAlgebra.sqZeroLift_act_by_derivation
```

```en
#check HigherAlgebra.f2Etale_is_formally_unramified
#check HigherAlgebra.etale_f2_sqZero_lifting_equiv
#check HigherAlgebra.singular_dualNumbers_sqZero_lift_obstructed
#print axioms HigherAlgebra.etale_f2_sqZero_lifting_equiv
#print axioms HigherAlgebra.singular_dualNumbers_sqZero_lift_obstructed
```

Claiming that the naive inclusion $a + b x \mapsto a + b t + 0 \cdot t^2$ defines
a multiplicative homomorphism $\mathbb{F}_2[x]/(x^2) \to \mathbb{F}_2[t]/(t^3)$
is deterministically rejected (`NC-16b` Part 2):

```en invalid
-- NC-16b Part 2: In F_2[x]/(x^2), x * x = 0, whereas in F_2[t]/(t^3), t * t = t^2 != 0!
def naiveSqZeroLift (u : Prod Bool Bool) : HigherAlgebra.F2Trunc3Car :=
  (u.fst, (u.snd, false))

theorem forgedNaiveSqZeroMul :
    naiveSqZeroLift (HigherAlgebra.crMul HigherAlgebra.F2DualCommRing1 (false, true) (false, true)) =
      HigherAlgebra.f2Trunc3Mul (naiveSqZeroLift (false, true)) (naiveSqZeroLift (false, true)) :=
  rfl
```
