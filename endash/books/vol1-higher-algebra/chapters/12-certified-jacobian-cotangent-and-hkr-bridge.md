<a id="chapter-12"></a>

# Chapter 12. LCF-Certified Symbolic Jacobians, Naive Cotangent Homology, and the Arithmetic HKR Bridge

Chapter 11 explained conceptually why étale algebras lift uniquely while
singular algebras encounter obstructions in degree 1 of $\mathbb{L}_{B/R}$. How
do we **compute and machine-certify** $\Omega^1_{B/R} = H_0(\mathbb{L}_{B/R})$
and $H_1(\mathbb{L}_{B/R})$ for concrete finitely presented commutative algebras
$B = R[x_1, \dots, x_n]/(f_1, \dots, f_m)$ over arbitrary base rings
$R \in \{\mathbb{F}_2, \mathbb{Z}, \mathbb{Q}\}$?

For a polynomial presentation $I = (f_1, \dots, f_m) \subseteq P = R[x_1, \dots, x_n]$
with $B = P/I$, the **naive cotangent complex** ([Stacks](#ref-stacks) `08P5`,
[Illusie 1971](#ref-illusie)) is the two-term $B$-module complex in homological
degrees $1$ and $0$:

$$
\mathbb{L}^{\mathrm{naive}}_{B/R} \;:\quad
I/I^2 \xrightarrow{\;d_{\mathbb{L}}\;} B \otimes_P \Omega^1_{P/R} \cong \bigoplus_{j=1}^n B\,dx_j,
\qquad
d_{\mathbb{L}}([f_k]) \;=\; \sum_{j=1}^n \overline{\frac{\partial f_k}{\partial x_j}}\,dx_j.
$$

Its zeroth homology is canonically **$H_0(\mathbb{L}^{\mathrm{naive}}_{B/R}) \cong \Omega^1_{B/R}$**
(@ha[7.3.4.14] / @stacks[00RO]), while **$H_1(\mathbb{L}^{\mathrm{naive}}_{B/R}) = \ker(I/I^2 \to \bigoplus B\,dx_j)$**
vanishes whenever $R \to B$ is smooth or étale (@ha[7.3.3.5], @ha[7.5.1.1] /
@stacks[00U0]) and detects non-smooth singular syzygies when $R \to B$ is
ramified (@ha[7.4.1.26] / @stacks[08P5]).

This chapter unites `src/cas/cotangent_deformation.ts`,
`src/stdlib/cotangent_bridge.ts`, and `HigherAlgebra.CertifiedCotangent`
(`by cas_cotangent`, `0` axioms, `0 LOC` TCB delta),building on Volume 0's
Smith Normal Form LCF certificates (@vol0[chapter-31]).

> **Alignment Box 12.1 — Multi-Source Synthesis: LCF-Certified Jacobian Cotangent Complex & Arithmetic HKR Comparison (@ha[5.3.3.1], @ha[7.3.3.5], @ha[7.3.4.14], @ha[7.4.1.26], @ha[7.5.1.1] / @kerodon[01CE] / @kerodon[01CK] / @stacks[00RO] / @stacks[08P5] / @stacks[00U0] / @stacks[09PF]).**
>
> - **Trusted-Kernel LCF Verification (`${ns}.CotangentCert` & `${ns}.DerivationCert`, `0` axioms):**
>   Inside `checkTerm`, `${ns}.CotangentCert` (`ns` $\in$ `{F2Field, IntRing, RatRing}`)
>   verifies **from first principles**:
>   1. **Commutative Unital Associative Algebra Laws:** checks `AlgAssocUnital(d, leftMats)`
>      together with commutativity `rightMats = leftMats`;
>   2. **Exact Relation Annihilation (`_cotEvalAllRels`):** evaluates every
>      defining polynomial $f_k(\bar{x}_1, \dots, \bar{x}_n)$ inside $B$ inside
>      the kernel and verifies $f_k(\bar{x}) = 0_{d \times d}$ for all $k$;
>   3. **Kernel-Computed Symbolic Partial Derivatives (`cotangentDiff`):**
>      differentiates every monomial $c \prod x_j^{e_j} \mapsto c \cdot e_j x_j^{e_j - 1} \prod_{i \neq j} x_i^{e_i}$
>      **inside the trusted kernel** and assembles the $(n d) \times (m d)$ block
>      Jacobian matrix $J$, preventing any substitution of a forged Jacobian;
>   4. **Saturated SNF Homology + Leibniz `DerivationCert`:** verifies saturated
>      rank-nullity $r + z = m_{\mathrm{mid}}$, split-injective $Z_{\mathrm{left}} \cdot Z = I_z$,
>      and unimodular Smith Normal Form certificates for $H_0(\mathbb{L})$ and
>      $H_1(\mathbb{L})$, while `DerivationCert` independently checks $D(1_B) = 0$
>      and $D(e_a e_b) = e_a D(e_b) + e_b D(e_a)$!
> - **Anti-Forgery Soundness Guard (`NC-16b` Part 3):**
>   Forged operators violating $D(1) = 0$ (`D = I_2`) or violating the Leibniz
>   rule ($D(x^2) = 1 \neq 2 x D(x) = 0$ on $\mathbb{F}_2[x]/(x^3)$), relations
>   that fail to vanish in $B$ ($x^2 - 1$ on $\mathbb{Z}[x]/(x^2)$), and forged
>   claims that $H_1(\mathbb{L}_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}}) = 0$ or that
>   $\Omega^1_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}}$ is torsion-free are all
>   deterministically rejected by both `checkTerm` and `by cas_cotangent`!

## 12.1 Separating Étale, Smooth Laurent, and Singular Algebras (`by cas_cotangent`)

Across $\mathbb{F}_2$, $\mathbb{Z}$, and $\mathbb{Q}$, the Jacobian cotangent
engine cleanly separates the three fundamental geometric regimes of commutative
algebras (@ha[7.3.3.5], @ha[7.5.1.1], @stacks[00S2], @stacks[00U0], @stacks[08P5]):

| Geometric Regime & Presentation $B/R$ | Jacobian $d_{\mathbb{L}}$ | Certified $H_0(\mathbb{L}) = \Omega^1_{B/R}$ | Certified $H_1(\mathbb{L})$ | `.en` Theorems (`HigherAlgebra.CertifiedCotangent`) |
| --- | --- | --- | --- | --- |
| **Étale** $R[e]/(e^2 - e) \cong R \times R$ | $(2e - 1) = \begin{pmatrix} -1 & 0 \\ 2 & 1 \end{pmatrix} \in GL_2(R)$ | **$0$** (unramified) | **$0$** (unobstructed) | `f2_etale_cotangent_h0_vanishes`, `z_etale_cotangent_h0_vanishes`, `z_etale_cotangent_h1_vanishes` |
| **Smooth Laurent** $R[x, y]/(x y - 1)$ at $(1, 1)$ | $(\bar{y}, \bar{x})^T = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$ | **$R^1$** (projective rank 1) | **$0$** (smooth!) | `z_smooth_laurent_h0_rank1`, `z_smooth_laurent_h1_vanishes` |
| **Singular** $\mathbb{F}_2[x]/(x^2)$ | $(2\bar{x}) = 0_{2 \times 2}$ | **$\mathbb{F}_2^2$** | **$\mathbb{F}_2 \neq 0$** (`[x^2]`, `[x^3]`) | `f2_dual_cotangent_h0_rank2`, `f2_dual_cotangent_h1_nonzero` |
| **Singular** $\mathbb{Z}[x]/(x^2)$ | $(2\bar{x}) = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$ | **$\mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$** ($dx$ free, $x\,dx$ 2-torsion!) | **$\mathbb{Z}^1 \neq 0$** (`[x \cdot x^2]`) | `z_dual_omega1_two_torsion`, `z_dual_cotangent_h1_nonzero` |

<!-- evidence:VOL1-CH12-CERTIFIED-ETALE-AND-SMOOTH-JACOBIAN -->

## 12.2 The Arithmetic HKR Torsion Bridge: $HH_1(\mathbb{Z}[x]/(x^2)) \cong \Omega^1_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}}$

Look closely at the bottom row of the table above. On the integral dual numbers
$B = \mathbb{Z}[x]/(x^2)$, differentiating $x^2 = 0$ imposes the Kähler relation

$$
d(x^2) \;=\; 2 x\,dx \;=\; 0 \quad \text{in } \Omega^1_{B/\mathbb{Z}} \cong \mathbb{Z}\cdot dx \oplus (\mathbb{Z}/2\mathbb{Z})\cdot (x\,dx),
$$

while the element $[x \cdot x^2]$ generates $\ker(d_{\mathbb{L}}) = H_1(\mathbb{L}_{B/\mathbb{Z}}) \cong \mathbb{Z}^1 \neq 0$.
Comparing with [Chapter 9](#chapter-9)'s Hochschild homology theorem
`z_dual_hh1_two_torsion` (@ha[5.3.3.1] / @stacks[09PF]) reveals an exact
machine-checked arithmetic match (`z_dual_hkr_hh1_omega1_torsion_match`):
**both** $HH_1(\mathbb{Z}[x]/(x^2))$ (`by cas_hochschild`) and
$\Omega^1_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}}$ (`by cas_cotangent`) have Smith
Normal Form diagonal `[[2, 0], [0, 0]]`, witnessing the HKR isomorphism in
degree 1 even in the presence of integral 2-torsion!
<!-- evidence:VOL1-CH12-CERTIFIED-DUAL-HKR-TORSION -->
<!-- evidence:VOL1-CH12-NC16B3-COTANGENT-ANTIFORGERY -->

Together with Volume 0's Grothendieck fibrations, descent cocycles, `Sheafify`
HIT, and $\mathbb{P}^1_R$ Čech cohomology (@vol0[chapter-19], @vol0[chapter-20],
@vol0[chapter-24]), Chapters 10–12 complete all **`29 / 29` (`100%`)** entries
of `books/catalogs/lurie-ha-map.json` with `0` axioms and lay the direct
foundation for **Volume II: *Synthetic & Computational Algebraic Geometry***.

## 12.3 Verified Literate `.en` Session

```en
import HigherAlgebra.CertifiedCotangent

theorem ch12EtaleZCotangentH0Zero :
    IntRing.CotangentCert 2 HigherAlgebra.zEtaleAlg 1 1
      HigherAlgebra.zGen01 HigherAlgebra.expEtaleIdem
      [[HigherAlgebra.zOne, HigherAlgebra.zNegOne]]
      0 2 HigherAlgebra.zZero0x2 HigherAlgebra.zId2 := by
  cas_cotangent

theorem ch12SmoothLaurentH1Zero :
    IntRing.CotangentCert 1 HigherAlgebra.zRank1Alg 2 1
      HigherAlgebra.zLaurentPt11 HigherAlgebra.expLaurentHyp
      [[HigherAlgebra.zOne, HigherAlgebra.zNegOne]]
      1 0 HigherAlgebra.zLaurentDiag2x1 HigherAlgebra.zZero0x0 := by
  cas_cotangent
```

```en
theorem ch12DualZOmega1TwoTorsion :
    IntRing.CotangentCert 2 HigherAlgebra.zDualAlg 1 1
      HigherAlgebra.zGen01 HigherAlgebra.expDualSq
      [[HigherAlgebra.zOne]]
      0 2 HigherAlgebra.zZero0x2 HigherAlgebra.zTwoDiag2 := by
  cas_cotangent

#check HigherAlgebra.z_dual_hkr_hh1_omega1_torsion_match
#print axioms ch12EtaleZCotangentH0Zero
#print axioms ch12SmoothLaurentH1Zero
#print axioms ch12DualZOmega1TwoTorsion
```

Claiming that singular $\mathbb{Z}[x]/(x^2)$ has vanishing $H_1(\mathbb{L}) = 0$
(`zCols = 0`) is deterministically rejected by `by cas_cotangent` (`NC-16b` Part 3):

```en invalid
-- NC-16b Part 3: Singular Z[x]/(x^2) has H_1(L) ≅ Z^1 (zCols = 1), NOT 0!
theorem badSmoothDualClaim :
    IntRing.CotangentCert 2 HigherAlgebra.zDualAlg 1 1
      HigherAlgebra.zGen01 HigherAlgebra.expDualSq
      [[HigherAlgebra.zOne]]
      1 0 HigherAlgebra.zTwoDiag2 HigherAlgebra.zZero0x0 := by
  cas_cotangent
```
