<a id="chapter-9"></a>

# Chapter 9. Two-Sided Bar Resolutions, Derived Tensor Products, and Certified Hochschild Homology

Chapter 8's set-level relative tensor product $M \otimes_A N$ (`RelTensorSet`)
captures $\mathrm{Tor}_0^A(M, N)$. In homotopical and derived algebra, its full
derived tower $\mathrm{Tor}_n^A(M, N) = \pi_n(M \otimes_A^{\mathbb{L}} N)$ is
computed by the **normalized two-sided Bar complex** $B_\bullet(M, A, N)$
(@ha[4.4.2.8] / @kerodon[01BA]), while closing the two module ends around the
diagonal $(A, A)$-bimodule yields the **cyclic Hochschild complex**
$\bar{C}_\bullet(A, A)$ and **Hochschild homology**
$HH_n(A) \simeq \mathrm{Tor}_n^{A \otimes A^{\mathrm{op}}}(A, A)$
(@ha[5.3.3.1] / @kerodon[01CE] / @stacks[09PF], [Loday 1998](#ref-loday)).

The word construction in Chapter 8 allows a space of generators. Passing to
its set truncation forgets higher paths. The bar calculations below work
with explicit chain groups and differentials. Their certificates concern
homology of those complexes and leave the full space of coherent module
maps open.

This chapter unites `src/cas/bar_hochschild.ts`, `src/stdlib/bar_hochschild_bridge.ts`,
and `HigherAlgebra.BarHochschild` (`by cas_bar_tor` and `by cas_hochschild`,
`0` axioms), building on Volume 0's commutative algebra (@vol0[chapter-21]),
Circle factorization intuition (@vol0[chapter-26]), and Smith Normal Form LCF
certificates (@vol0[chapter-31]).

> **Alignment Box 9.1 — Multi-Source Synthesis: Two-Sided Bar $\mathrm{Tor}^A_*$ & Hochschild Homology $HH_*(A)$ (@ha[4.4.2.8], @ha[5.3.3.1] / @kerodon[01BA] / @kerodon[01CE] / @stacks[09PF] / @mathlib[RingTheory.HochschildHomology.Basic]).**
>
> - **Classical Simplicial & Factorization-Homology Approach (*Higher Algebra* §4.4.2 & §5.3.3, [Stacks](#ref-stacks) `09PF`, [Loday 1998](#ref-loday)):**
>   $B_n(M, A, N) = M \otimes \bar{A}^{\otimes n} \otimes N$ and
>   $\bar{C}_n(A) = A \otimes \bar{A}^{\otimes n}$ ($\bar{A} := A / R \cdot 1_A$)
>   carry alternating face differentials. Associativity of the algebra
>   and its module actions gives the cancellations in the square. By
>   Hochschild–Kostant–Rosenberg (HKR), étale algebras have $HH_n = 0$ for all
>   $n \ge 1$, whereas singular nilpotent extensions exhibit infinite periodic
>   homology.
> - **Trusted-Kernel LCF Certification in `endash` (`${ns}.BarTorCert`, `${ns}.HochschildCert`, `0` axioms):**
>   Rather than trusting external matrix inputs blindly, the trusted kernel
>   definitions `${ns}.HochschildCert` and `${ns}.BarTorCert` (`ns` $\in$
>   `{F2Field, IntRing, RatRing}`) verify **inside `checkTerm`**:
>   1. **Algebra & Module Axioms (`AlgAssocUnital`, `BarModuleLaws`):** exact
>      $d \times d \times d$ tensor shape, two-sided unitality $L_0 = I_d = R_0$,
>      full associativity $R_c \cdot L_a = L_a \cdot R_c$ for all $a, c$, and
>      Kronecker module associativity;
>   2. **Kernel-Evaluated Kronecker Differentials (`barDiff`, `hochschildDiff`):**
>      $\partial_n$ and $b_n$ are computed inside the kernel directly from
>      `leftMats`, `actRight`, and `actLeft`, preventing boundary-matrix
>      substitution;
>   3. **Saturated Rank-Nullity + `CohomologyCert`:** checks $r + z = m$,
>      non-zero diagonal prefix on $D_{\mathrm{out}}$, split-injective
>      $Z_{\mathrm{left}} \cdot Z = I_z$ (locking $\mathrm{im}(Z) = \ker(d_{\mathrm{out}})$
>      even over $\mathbb{Z}$!), and unimodular Smith Normal Form certificates
>      for $D_H$.
> - **Anti-Forgery Soundness Guard (`NC-15b` Part 3):**
>   The 3D unital non-associative algebra $A_{\mathrm{na}} = \mathrm{span}\{1, x, y\}$
>   ($x^2 = y,\; yx = y,\; xy = y^2 = 0$, so $(xx)x = y \neq 0 = x(xx)$)
>   concretely violates $b_1 \circ b_2 \neq 0$ and $\partial_1 \circ \partial_2 \neq 0$,
>   and is deterministically rejected—along with understated cycle ranks and
>   forged Betti/torsion invariants—by both `checkTerm` and `.en` tactics!

## 9.1 Normalized Two-Sided Bar Resolution and Group Homology (`by cas_bar_tor`)

Let $A$ be a free rank-$d$ unital associative $R$-algebra with $e_0 = 1_A$ and
$\bar{A} = \mathrm{span}\{e_1, \dots, e_{d-1}\}$ ($\bar{d} = d - 1$). On
$B_n(M, A, N) = M \otimes_R \bar{A}^{\otimes n} \otimes_R N$, the alternating
face differential $\partial_n : B_n \to B_{n-1}$ contracts the right action
$\bar{\rho}$ at $i = 0$, reduced multiplication $\bar{\mu}$ at $1 \le i \le n-1$,
and left action $\bar{\lambda}$ at $i = n$ (@ha[4.4.2.8], @kerodon[01BA],
@mathlib[Algebra.Homology.GroupHomology]):

| Algebra $A$ & Modules $(M, N)$ | Degree $n$ | Certified $\mathrm{Tor}_n^A(M, N)$ | `.en` Theorem (`HigherAlgebra.BarHochschild`) |
| --- | --- | --- | --- |
| Étale $\mathbb{F}_2 \times \mathbb{F}_2$, $(M, N) = (\mathbb{F}_2^{(1)}, \mathbb{F}_2^{(2)})$ | $n = 0$ | **$0$** (orthogonal idempotents) | `f2_etale_bar_tor0_orthog_vanishes` |
| Étale $\mathbb{F}_2 \times \mathbb{F}_2$, $(M, N) = (\mathbb{F}_2^{(1)}, \mathbb{F}_2^{(1)})$ | $n = 1$ | **$0$** (separable projectivity) | `f2_etale_bar_tor1_vanishes` |
| Dual numbers $\mathbb{F}_2[x]/(x^2)$, $(\mathbb{F}_2, \mathbb{F}_2)$ | $n = 1, 2$ | **$\mathbb{F}_2$** (infinite resolution) | `f2_dual_bar_tor1_rank1`, `f2_dual_bar_tor2_rank1` |
| Integral group ring $\mathbb{Z}[C_2] = \mathbb{Z}[g]/(g^2 - 1)$, $(\mathbb{Z}, \mathbb{Z})$ | $n = 1$ | **$\mathbb{Z}/2\mathbb{Z} \cong H_1(BC_2; \mathbb{Z})$** | `z_c2_bar_tor1_group_homology_z2` |

<!-- evidence:VOL1-CH9-TWO-SIDED-BAR-TOR -->

## 9.2 Cyclic Hochschild Homology $HH_n(A)$: Étale Vanishing vs. Singular Periodicity (`by cas_hochschild`)

On $\bar{C}_n(A) = A \otimes_R \bar{A}^{\otimes n}$, replacing the outer module
actions by right multiplication $d_0(a_0 [a_1, \dots, a_n]) = (a_0 a_1)[a_2, \dots, a_n]$
and the cyclic wrap-around $d_n(a_0 [a_1, \dots, a_n]) = (a_n a_0)[a_1, \dots, a_{n-1}]$
yields the Hochschild boundary $b_n = \sum_{i=0}^n (-1)^i d_i$ (@ha[5.3.3.1],
@kerodon[01CE], @stacks[09PF], @mathlib[RingTheory.HochschildHomology.Basic]).

The following formulas describe the periodic pattern of the
differentials. The cited matrix certificates check particular
degrees and coefficient rings. To infer vanishing in every positive
degree one needs the general formula in the indicated bases and
the alternating zero and invertible differentials. An independent
calculation in three degrees alone cannot imply periodicity.

Compare two rank-2 commutative $R$-algebras with **identical** underlying chain
ranks $\mathrm{rank}_R(\bar{C}_n) = 2 \cdot 1^n = 2$:

1. **Separable Étale Product $A_{\mathrm{et}} = R \times R \cong R[e]/(e^2 - e)$:**
   In basis $\{1, e\} \otimes [\bar{e}^n]$, $b_{2m+1} = 0_{2 \times 2}$ whereas
   $b_{2m} = \begin{pmatrix} -1 & 0 \\ 2 & 1 \end{pmatrix}$ has determinant $-1 \in R^\times$
   over *every* ring $R \in \{\mathbb{F}_2, \mathbb{Z}, \mathbb{Q}\}$! Hence
   $HH_0(R \times R) \cong R^2$ while **$HH_n(R \times R) = 0$ for all $n \ge 1$**
   (`f2_etale_hh0_rank2`, `f2_etale_hh1_vanishes`, `f2_etale_hh2_vanishes`).
2. **Singular Dual Numbers $A_{\mathrm{dual}} = R[x]/(x^2)$:**
   Because $x^2 = 0$, all interior faces vanish and $b_{2m+1} = 0_{2 \times 2}$,
   while $b_{2m} = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$! This single
   matrix simultaneously explains all three characteristic regimes certified by
   `endash`:
   - Over $\mathbb{Q}$ (`RatRing`): $\mathrm{rank}(b_{2m}) = 1 \implies HH_k(\mathbb{Q}[x]/(x^2)) \cong \mathbb{Q}$ ($k \ge 1$, `BarHH.q_dual_hh1_rank1_cert`);
   - Over $\mathbb{F}_2$ (`F2Field`): $2 \equiv 0 \implies b_{2m} = 0 \implies HH_k(\mathbb{F}_2[x]/(x^2)) \cong \mathbb{F}_2^2$ ($k = 1, 2, 3$, `f2_dual_hh1_periodic`..`f2_dual_hh3_periodic`);
   - Over $\mathbb{Z}$ (`IntRing`): Smith Normal Form invariant factor $2 \implies$
     **$HH_1(\mathbb{Z}[x]/(x^2)) \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$**
     (`z_dual_hh1_two_torsion`)!
<!-- evidence:VOL1-CH9-HOCHSCHILD-ETALE-VS-SINGULAR -->

## 9.3 Bridge to Deformation Theory: Étale Lifting Invariance and HKR Comparison

Why does $HH_1(\mathbb{Z}[x]/(x^2)) \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$
exhibit arithmetic 2-torsion while $HH_n(R \times R) = 0$ vanishes identically?
Chapters [11](#chapter-11) and [12](#chapter-12) answer both halves via the
**relative cotangent complex** $\mathbb{L}_{B/A}$ (@ha[7.3.4.14], @ha[7.5.1.1] /
@kerodon[01D2] / @stacks[00U0]):

> **Formal status — checked (`HigherAlgebra.EtaleInvariance`, `HigherAlgebra.CertifiedCotangent`).**
> Evidence `VOL1-CH9-THH-ETALE-HORIZON`. Chapter 11 proves that separable étale
> $\mathbb{F}_2 \times \mathbb{F}_2$ has vanishing derivations
> (`f2Etale_is_formally_unramified`) and unique constructive Hensel square-zero
> lifting (`etale_f2_sqZero_lifting_equiv`, @ha[7.5.1.1]), while Chapter 12
> kernel-certifies $H_0(\mathbb{L}) = H_1(\mathbb{L}) = 0$ on $R[e]/(e^2 - e)$
> and matches $\Omega^1_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}} \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$
> (`z_dual_hkr_hh1_omega1_torsion_match`) directly against `z_dual_hh1_two_torsion`!
<!-- evidence:VOL1-CH9-THH-ETALE-HORIZON -->

## 9.4 Verified Literate `.en` Session

```en
import HigherAlgebra.BarHochschild

theorem ch9EtaleHH1Vanishes :
    F2Field.HochschildCert 2 HigherAlgebra.f2EtaleAlg 1 2
      HigherAlgebra.f2Zero2 HigherAlgebra.f2Id2 := by
  cas_hochschild

theorem ch9DualZHH1TwoTorsion :
    IntRing.HochschildCert 2 HigherAlgebra.zDualAlg 1 2
      HigherAlgebra.zZero2 HigherAlgebra.zTwoDiag2 := by
  cas_hochschild
```

```en
theorem ch9GroupHomologyBC2 :
    IntRing.BarTorCert 2 HigherAlgebra.zC2Alg 1 HigherAlgebra.zTrivMod 1 HigherAlgebra.zTrivMod
      1 1 HigherAlgebra.zZero1 HigherAlgebra.zTwo1 := by
  cas_bar_tor

#print axioms ch9EtaleHH1Vanishes
#print axioms ch9DualZHH1TwoTorsion
#print axioms ch9GroupHomologyBC2
```

Claiming that singular dual numbers $\mathbb{F}_2[x]/(x^2)$ enjoy étale
Hochschild vanishing $HH_1 = 0$ is deterministically rejected (`NC-15b` Part 3):

```en invalid
-- NC-15b Part 3: HH_1(F_2[x]/(x^2)) has rank 2, NOT 0 (dHDiag = f2Zero2 != f2Id2)!
theorem badDualHH1Vanishes :
    F2Field.HochschildCert 2 HigherAlgebra.f2DualAlg 1 2
      HigherAlgebra.f2Zero2 HigherAlgebra.f2Id2 := by
  cas_hochschild
```
