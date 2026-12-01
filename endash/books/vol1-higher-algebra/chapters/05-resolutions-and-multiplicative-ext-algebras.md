<a id="chapter-5"></a>

# Chapter 5. Projective Resolutions and Multiplicative Graded `Ext` Algebras

Additive `Ext` groups alone cannot distinguish rings with identical Betti
numbers: for example, a single generator in $\mathrm{Ext}^1_R(k, k)$ may square
to a non-zero class in $\mathrm{Ext}^2_R(k, k)$ (forming a polynomial algebra
$k[v]$ over a hypersurface singularity) or square to zero (forming an exterior
algebra $\Lambda_k(e_1, \dots, e_n)$ over a regular Koszul ring). What separates
them is the **multiplicative Yoneda cup product** (@ha[1.1.2.15] / @kerodon[017P]),
induced synthetically by composition of shifted morphisms in the stable homotopy
category $h\mathcal{C}$ and computed classically by lifting cocycles to chain
maps across projective resolutions (@ha[1.3.2.7] / @kerodon[01A8],
[Weibel 1994](#ref-weibel)).

This concluding chapter of Wave 7 unites `endash`'s constructive chain-homotopy
`Ext` recovery (`Cat.StableExt`), LCF-certified `Ext`/`Tor` resolutions
(`by cas_ext`), and **LCF-certified multiplicative graded `Ext` Yoneda-product
algebras** (`src/cas/ext_algebra.ts`, `by cas_ext_mul`), building on Volume 0's
commutative algebra and homological foundations (@vol0[chapter-17],
@vol0[chapter-21], @vol0[chapter-30], @vol0[chapter-31]).

> **Alignment Box 5.1 — Projective Resolutions & Multiplicative Yoneda `Ext` Algebras (@ha[1.3.2.7] / @kerodon[01A8] and @ha[1.1.2.15] / @kerodon[017P]).**
>
> - **Classical Derived-Category Approach (*Higher Algebra* §1.1.2 & §1.3.2):**
>   In $\mathcal{D}^-(R)$, $\mathrm{Ext}^n_R(M, N) \simeq \pi_0\mathrm{Map}_{\mathcal{D}(R)}(M, N[n])$,
>   and composition $k \xrightarrow{\alpha} k[p] \xrightarrow{\beta[p]} k[p+q]$
>   agrees with lifting a $p$-cocycle $\alpha : P_p \to k$ along $P_\bullet \to k$
>   to an $R$-linear chain map $\tilde{\alpha}_q : P_{p+q} \to P_q$ and composing
>   $\beta \circ \tilde{\alpha}_q : P_{p+q} \to k$.
> - **Synthetic + LCF-Certified `endash` Formulation (`Cat.StableExt`, `src/cas/ext_algebra.ts`, `HigherAlgebra.SmashProduct`, `0` axioms):**
>   `StableExt.yonedaCup` defines synthetic Yoneda composition directly on
>   `StableExt.Ext`, while `by cas_ext_mul` solves polynomial chain-map lifting
>   equations $d_1 \cdot \tilde{\alpha}_1 = \alpha_0 \cdot d_2$ over $\mathbb{F}_2[x, y]$
>   and $\mathbb{F}_2[x]/(x^2)$ and emits kernel-checked certificates:
>   - `ExtAlg.YonedaNonzeroCert` verifies $d_1 d_2 = 0$ over $R$, the chain-map
>     lift equation $d_1 \tilde{\alpha}_1 = \alpha_0 d_2$ over $R$, augmentation
>     killing $\epsilon(d_2) \cdot w = 0$, and non-vanishing separation
>     $\epsilon(\beta \cdot \tilde{\alpha}_1) \cdot w = [[1]]$ over $\mathbb{F}_2$!
>   - `ExtAlg.YonedaZeroCert` verifies $d_1 d_2 = 0$, $d_1 \tilde{\alpha}_1 = \alpha_0 d_2$,
>     and an explicit coboundary witness $u \cdot \epsilon(d_2) = \epsilon(\beta \cdot \tilde{\alpha}_1)$!
> - **Anti-Forgery Soundness Guard (`NC-14b` Part 2):**
>   Forged non-chain-map lifts ($d_1 \tilde{\alpha}_1 \neq \alpha_0 d_2$), forged
>   separating vectors, and swapped zero/non-zero cohort claims are
>   deterministically rejected by both `cas_ext_mul` and kernel `declareTheorem`.

## 5.1 Constructive Cochain-Homotopy `Ext` and Certified `by cas_ext` Resolutions

Before introducing multiplicative structure, `Cat.StableExt` and `Cat.SpectralSeq`
establish additive derived functors (@ha[1.3.2.7], @kerodon[01A8]) by two
complementary `0`-axiom routes:

1. **Direct Constructive Cochain Homotopies (`Cat.StableExt`):**
   - Negative extensions vanish on discrete modules (`StableExt.ext_neg1_discrete_vanishes`);
   - Over $\mathbb{Z}$, Bockstein extensions satisfy $\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/2\mathbb{Z}) \simeq \mathrm{Bool}$
     (`ext1_Z_Z2_Z2_bockstein_nonsplit`) and $\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}) \simeq \mathrm{Bool}$
     (`ext1_Z_Z2_Z_equiv_bool`);
   - Over $k[x]$, Koszul self-extensions satisfy $\mathrm{Ext}^1_{\mathbb{F}_2[x]}(\mathbb{F}_2, \mathbb{F}_2) \simeq \mathrm{Bool}$
     and $\mathrm{Ext}^1_{\mathbb{Q}[x]}(\mathbb{Q}, \mathbb{Q}) \simeq \mathrm{Rat}$
     (`koszul_F2x_gen_not_coboundary`, `koszul_Qx_ext1_equiv_rat`).
<!-- evidence:VOL1-CH5-CONSTRUCTIVE-MODULE-EXT -->

2. **LCF-Certified `BigInt` Resolutions & 2-Variable Schreyer Syzygies (`by cas_ext`):**
   - Over $\mathbb{Z}$: $\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/6\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$
     and $\mathrm{Tor}_1^{\mathbb{Z}}(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/6\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$
     (`SpectralSeq.ext1_z4_z6_gcd2_cert`, `SpectralSeq.tor1_z4_z6_gcd2_cert`);
   - Over $\mathbb{F}_2[x, y]$: Schreyer-syzygy Koszul resolutions certify Betti
     numbers $(1, 2, 1)$ across degrees $0, 1, 2$ (`SpectralSeq.koszul_f2xy_ext1_cert`,
     `SpectralSeq.koszul_f2xy_ext2_cert`).
<!-- evidence:VOL1-CH5-CERTIFIED-EXT-TOR-CAS -->

## 5.2 Benchmark 1: Polynomial Graded `Ext` Over Dual Numbers $\mathbb{F}_2[x]/(x^2)$

Consider the dual-numbers ring $R = \mathbb{F}_2[x]/(x^2)$ (`modX2 = true`),
which has the infinite 1-periodic projective resolution of $\mathbb{F}_2$:

$$
\cdots \xrightarrow{\ [x]\ } R \xrightarrow{\ [x]\ } R \xrightarrow{\ [x]\ } R \longrightarrow \mathbb{F}_2 \longrightarrow 0.
$$

Because $x^2 = 0$ in $R$, $d_1 \cdot d_2 = [x] \cdot [x] = [0]$. Lifting the
degree-1 generator cocycle $v = [1] \in \mathrm{Ext}^1_R(\mathbb{F}_2, \mathbb{F}_2)$
across $d_1 \cdot \tilde{v}_1 = v \cdot d_2 = [x]$ yields the identity chain map
$\tilde{v}_1 = [1]$, so the Yoneda cup square is

$$
\epsilon(v \cdot \tilde{v}_1) = [1] \neq 0 \in \mathrm{Ext}^2_R(\mathbb{F}_2, \mathbb{F}_2)
$$

because the augmented coboundary map $\epsilon([x]) = [0]$ vanishes identically!
In `HigherAlgebra.f2_dual_yoneda_v_sq_nonzero`, `by cas_ext_mul` synthesizes and
kernel-verifies this `YonedaNonzeroCert` witness, certifying polynomial
non-nilpotence $v \smile v \neq 0$ in $\mathrm{Ext}^*_R(\mathbb{F}_2, \mathbb{F}_2) \cong \mathbb{F}_2[v]$.
<!-- evidence:VOL1-CH5-YONEDA-DUAL-NUMBERS-POLY -->

## 5.3 Benchmark 2: Exterior Graded `Ext` Over Bivariate Koszul $\mathbb{F}_2[x, y]$

Contrast this with the regular bivariate polynomial ring $R = \mathbb{F}_2[x, y]$
(`modX2 = false`) and its length-2 Koszul resolution of $\mathbb{F}_2$:

$$
0 \longrightarrow R \xrightarrow{\ d_2 = \begin{bmatrix} y \\ x \end{bmatrix}\ } R^2 \xrightarrow{\ d_1 = \begin{bmatrix} x & y \end{bmatrix}\ } R \longrightarrow \mathbb{F}_2 \longrightarrow 0
$$

(over $\mathbb{F}_2$, $-y = +y$, so $d_1 d_2 = [xy + xy] = [0]$). Let
$e_1 = [1, 0]$ and $e_2 = [0, 1]$ denote the two basis cocycles of
$\mathrm{Ext}^1_{\mathbb{F}_2[x, y]}(\mathbb{F}_2, \mathbb{F}_2) \cong \mathbb{F}_2^2$:

| Yoneda Cup Pair | Chain-Map Lift $\tilde{\alpha}_1 : R \to R^2$ Solving $d_1 \tilde{\alpha}_1 = \alpha_0 d_2$ | Augmented Cup $\epsilon(\beta \cdot \tilde{\alpha}_1)$ | Class in $\mathrm{Ext}^2_{\mathbb{F}_2[x,y]}(\mathbb{F}_2, \mathbb{F}_2)$ | Verified `.en` Theorem (`HigherAlgebra.SmashProduct`) |
| --- | --- | --- | --- | --- |
| $e_1 \smile e_1$ | $\begin{bmatrix} 0 \\ 1 \end{bmatrix}$ ($[x, y]\begin{bmatrix}0\\1\end{bmatrix} = [y] = [1,0]\begin{bmatrix}y\\x\end{bmatrix}$) | $[1,0]\begin{bmatrix}0\\1\end{bmatrix} = [0]$ | **$0$** (`YonedaZeroCert`) | `koszul_f2xy_yoneda_e1_sq_zero` |
| $e_2 \smile e_2$ | $\begin{bmatrix} 1 \\ 0 \end{bmatrix}$ ($[x, y]\begin{bmatrix}1\\0\end{bmatrix} = [x] = [0,1]\begin{bmatrix}y\\x\end{bmatrix}$) | $[0,1]\begin{bmatrix}1\\0\end{bmatrix} = [0]$ | **$0$** (`YonedaZeroCert`) | `koszul_f2xy_yoneda_e2_sq_zero` |
| $e_1 \smile e_2$ | $\tilde{e}_{1,1} = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ composed with $e_2 = [0, 1]$ | $[0,1]\begin{bmatrix}0\\1\end{bmatrix} = [1]$ | **$\neq 0$** (`YonedaNonzeroCert`) | `koszul_f2xy_yoneda_e1_e2_nonzero` |
| $e_2 \smile e_1$ | $\tilde{e}_{2,1} = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ composed with $e_1 = [1, 0]$ | $[1,0]\begin{bmatrix}1\\0\end{bmatrix} = [1]$ | **$\neq 0$** (`YonedaNonzeroCert`) | `koszul_f2xy_yoneda_e2_e1_nonzero` |

Together, these four `0`-axiom theorems certify the complete exterior algebra
multiplication table of $\mathrm{Ext}^*_{\mathbb{F}_2[x,y]}(\mathbb{F}_2, \mathbb{F}_2) \cong \Lambda_{\mathbb{F}_2}(e_1, e_2)$!
<!-- evidence:VOL1-CH5-YONEDA-KOSZUL-EXTERIOR -->

## 5.4 Bridge To Chapters 6–9: Localization, Day Convolution, Algebras, and Hochschild Homology

With Chapter 1's pointed smash product $X_* \wedge Y_*$ and $\Omega$-spectra
$\mathsf{Sp}$, Chapters 2–3's triangulated homotopy categories and Abelian
hearts $\mathcal{C}^\heartsuit$, Chapter 4's certified spectral sequences, and
Chapter 5's multiplicative `Ext` algebras complete, [Chapter 6](#chapter-6)–[Chapter 9](#chapter-9)
lift the space-level smash product along **Day convolution** (@ha[2.2.6.2]) to
the sphere prespectrum unit $\mathbb{S} := \Sigma^\infty S^0_*$ and symmetric
monoidal smash pairing on spectra (@ha[7.1.1.5] / @kerodon[01C0]), and develop
associative/commutative algebras, Barr–Beck monadicity, two-sided Bar
$\mathrm{Tor}^A_*$, and LCF-certified Hochschild homology $HH_*(A)$ (@ha[5.3.3.1]).

> **Formal status — checked (`HigherAlgebra.SymmetricMonoidalSpectra`).**
> Evidence `VOL1-CH5-E-INFTY-RING-SPECTRA-HORIZON` (@ha[7.1.1.5] / @kerodon[01C0]).
> Promoted in `0.2.0-endash`: `SpherePrespectrum`, left/right smash unit
> equivalences, graded smash symmetry, and bidegree Day smash–mapping adjunction
> are proved with `0` axioms in [Chapter 7](#chapter-7), while higher
> topological Hochschild homology $THH(A)$ is tracked at @ha[7.5.1.1] in
> [Chapter 9](#chapter-9).
<!-- evidence:VOL1-CH5-E-INFTY-RING-SPECTRA-HORIZON -->

## 5.5 Verified Literate `.en` Session

```en
import HigherAlgebra.SmashProduct

theorem ch5DualVSquareNonzero :
    ExtAlg.YonedaNonzeroCert true 1 1 1
      HigherAlgebra.dualD HigherAlgebra.dualD
      HigherAlgebra.dualGenV HigherAlgebra.dualGenV := by
  cas_ext_mul

theorem ch5KoszulE1SquareZero :
    ExtAlg.YonedaZeroCert false 1 2 1
      HigherAlgebra.koszulD1 HigherAlgebra.koszulD2
      HigherAlgebra.koszulE1 HigherAlgebra.koszulE1 := by
  cas_ext_mul
```

```en
theorem ch5KoszulCupNonzero :
    ExtAlg.YonedaNonzeroCert false 1 2 1
      HigherAlgebra.koszulD1 HigherAlgebra.koszulD2
      HigherAlgebra.koszulE2 HigherAlgebra.koszulE1 := by
  cas_ext_mul

#print axioms ch5DualVSquareNonzero
#print axioms ch5KoszulE1SquareZero
#print axioms ch5KoszulCupNonzero
```

Claiming that the dual-numbers generator $v \in \mathrm{Ext}^1_{\mathbb{F}_2[x]/(x^2)}(\mathbb{F}_2, \mathbb{F}_2)$
squares to zero is deterministically rejected (`NC-14b` Part 2):

```en invalid
-- NC-14b Part 2: v ⌣ v != 0 over F_2[x]/(x^2), so YonedaZeroCert fails closed!
theorem badDualSquareZero :
    ExtAlg.YonedaZeroCert true 1 1 1
      HigherAlgebra.dualD HigherAlgebra.dualD
      HigherAlgebra.dualGenV HigherAlgebra.dualGenV := by
  cas_ext_mul
```
