<a id="chapter-4"></a>

# Chapter 4. Massey Exact Couples and Certified Spectral Sequences

Once t-structures and abelian hearts are in place, filtered objects
$\cdots \to X_{p-1} \to X_p \to X_{p+1} \to \cdots$ in a stable category induce
interlocking long exact sequences of homotopy groups—packaged by Massey
([Massey 1952](#ref-massey); [Lurie 2017](#ref-lurie-ha), §1.2.2) into an
**exact couple** whose derived pages $(E_r, d_r)$ form a spectral sequence.

In traditional proof assistants, spectral sequences suffer from a painful split:
either they are formalized purely abstractly without ever computing a non-trivial
torsion page on a CW space, or they are computed in an external unverified CAS
whose output must be trusted on faith. `endash` closes that gap by uniting
categorical Massey exact couples over Volume 0's `AbelianCat` (@vol0[chapter-31])
with **LCF-certified Smith Normal Form page verification** (`by cas_spectral_seq`)
over $\mathbb{Z}$.

> **Alignment Box 4.1 — Exact Couples & Spectral Sequences (@ha[1.2.2.1] / @kerodon[019Z] and @ha[1.4.2.1] / @kerodon[0070]).**
>
> - **Classical Approach (*Higher Algebra* §1.2.2):** A $\mathbb{Z}$-indexed
>   tower in a stable $\infty$-category yields a bigraded exact couple $(A, E, i, j, k)$
>   in $\mathsf{Ab}$ with page differential $d_r = j_r \circ k_r$, $d_r^2 = 0$,
>   and $E_{r+1} \cong H(E_r, d_r)$.
> - **Synthetic + Computational `endash` Formulation (`Cat.SpectralSeq` & `src/cas/resolutions_spectral_seq.ts`, `0` axioms):**
>   `SpectralSeq.ExactCouple` formalizes $(A, E, i, j, k)$ inside any Volume 0
>   `AbelianCat`, proves $d \circ d = 0$ (`exact_couple_diff_sq_zero`), and
>   constructs the derived page window `derivedCouplePageWindow`. For concrete
>   filtered complexes (`FilteredComplex2`), the untrusted `BigInt` CAS solves
>   every page $E_r^{p,q}$ over $\mathbb{Z}$ (including torsion invariant factors)
>   and emits an explicit `IntRing.CohomologyCert` checked by the trusted NbE
>   kernel (`declareTheorem`).
> - **Anti-Forgery Soundness Guard (`NC-13b` Part 2):**
>   Any forged differential with $d_{\mathrm{out}} \circ d_{\mathrm{in}} \neq 0$,
>   any non-cycle kernel basis $Z$ ($d_{\mathrm{out}} Z \neq 0$), any broken
>   boundary factorization $Z R_H \neq d_{\mathrm{in}}$, or any wrong torsion
>   factor in $D_H$ is deterministically rejected by `checkTerm`!

## 4.1 Categorical Massey Exact Couples in `AbelianCat`

In `Cat.SpectralSeq`, a **Massey exact couple** inside an `AbelianCat`
(@vol0[chapter-31], @ha[1.2.2.1], @kerodon[019Z]) consists of objects $A, E$ and
morphisms

$$
A \xrightarrow{\ i\ } A \xrightarrow{\ j\ } E \xrightarrow{\ k\ } A
$$

satisfying $j \circ i = 0$, $k \circ j = 0$, and $i \circ k = 0$. Defining the
page differential by $d := j \circ k : E \to E$, associativity and zero
absorption in `PreadditiveCat` immediately yield (`SpectralSeq.exact_couple_diff_sq_zero`):

$$
d \circ d = (j \circ k) \circ (j \circ k) = j \circ (k \circ j) \circ k = j \circ 0 \circ k = 0.
$$

Taking homology in `AbelianCat` produces the derived page window
$E' = \ker(d)/\mathrm{im}(d)$ (`SpectralSeq.derivedCouplePageWindow`).
<!-- evidence:VOL1-CH4-MASSEY-EXACT-COUPLE -->

## 4.2 Certified Universal Coefficient Spectral Sequence (`UCSS`) on $\mathbb{R}P^2$

For cellular chains $C_\bullet(\mathbb{R}P^2; \mathbb{Z})$ with boundary
$d_2 = [2] : \mathbb{Z} \to \mathbb{Z}$ and $d_1 = [0]$, homology is
$H_0 = \mathbb{Z}$, $H_1 = \mathbb{Z}/2\mathbb{Z}$, and $H_2 = 0$. The Universal
Coefficient Spectral Sequence

$$
E_2^{p,q} = \mathrm{Ext}^p_{\mathbb{Z}}(H_q(X; \mathbb{Z}), \mathbb{Z}) \Longrightarrow H^{p+q}(X; \mathbb{Z})
$$

exhibits the classic degree-shift torsion phenomenon: even though
$\mathrm{Hom}_{\mathbb{Z}}(H_2(\mathbb{R}P^2), \mathbb{Z}) = 0$, the torsion in
$H_1(\mathbb{R}P^2) = \mathbb{Z}/2\mathbb{Z}$ shifts up by one degree through
$\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$
to produce $H^2(\mathbb{R}P^2; \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$, while
$H^1(\mathbb{R}P^2; \mathbb{Z}) = 0$. Both pages are certified in `GlobalEnv`
with `0` axioms (`SpectralSeq.ucss_rp2_h1_zero_cert`, `SpectralSeq.ucss_rp2_h2_torsion_cert`).
<!-- evidence:VOL1-CH4-CERTIFIED-UCSS-RP2 -->

## 4.3 Certified Atiyah–Hirzebruch Spectral Sequences (`AHSS`) Including $KU^*(\mathbb{R}P^2)$

For a CW filtration of $X$ and generalized cohomology spectrum $E \in \mathsf{Sp}$
(@ha[1.4.2.1], @kerodon[0070]), the Atiyah–Hirzebruch Spectral Sequence has

$$
E_2^{p,q} = H^p(X; E^q(\mathrm{pt})) \Longrightarrow E^{p+q}(X).
$$

Using `by cas_spectral_seq`, `Cat.SpectralSeq` computes and LCF-certifies five
geometric benchmarks in `GlobalEnv` (`0` axioms):

| Benchmark Space & Spectrum | Certified Page Entry | Invariant Classification | `Cat.SpectralSeq` Owner |
| --- | --- | --- | --- |
| Circle $S^1$, $H\mathbb{Z}$ | $E_2^{1,0}(S^1; \mathbb{Z})$ | $\mathbb{Z}$ (Betti $1$) | `SpectralSeq.ahss_s1_h1_cert` |
| 2-Torus $T^2 = S^1 \times S^1$, $H\mathbb{Z}$ | $E_2^{1,0}(T^2; \mathbb{Z})$ | $\mathbb{Z}^2$ (Betti $2$) | `SpectralSeq.ahss_torus_h1_cert` |
| Real Projective Plane $\mathbb{R}P^2$, $H\mathbb{Z}$ | $E_2^{2,0}(\mathbb{R}P^2; \mathbb{Z})$ | $\mathbb{Z}/2\mathbb{Z}$ (torsion `[2]`) | `SpectralSeq.ahss_rp2_e2_torsion_cert` |
| Complex Projective Plane $\mathbb{C}P^2$, $H\mathbb{Z}$ | $E_3^{2,0}(\mathbb{C}P^2; \mathbb{Z})$ | $\mathbb{Z}$ ($d_2 = 0$, Betti $1$) | `SpectralSeq.ahss_cp2_h2_cert` |
| $\mathbb{R}P^2$, 2-Periodic Complex K-Theory $KU$ | $E_2^{2,-2}(KU^*(\mathbb{R}P^2))$ | $\mathbb{Z}/2\mathbb{Z}$ (Bott $q = -2$ torsion `[2]`) | `SpectralSeq.ahss_ku_rp2_torsion_cert` |

<!-- evidence:VOL1-CH4-CERTIFIED-AHSS-TORUS-CP2-KU -->

## 4.4 Verified Literate `.en` Session

```en
import Cat.SpectralSeq

theorem ch4AhssRp2Torsion :
    IntRing.CohomologyCert 0 1 1 1
      []
      [[IntRing.two]]
      []
      [[IntRing.two]] := by
  cas_spectral_seq

theorem ch4AhssTorusRank2 :
    IntRing.CohomologyCert 1 2 1 2
      [[IntRing.zero, IntRing.zero]]
      [[IntRing.zero], [IntRing.zero]]
      [[IntRing.zero, IntRing.zero]]
      [[IntRing.zero], [IntRing.zero]] := by
  cas_spectral_seq
```

```en
#check @SpectralSeq.exact_couple_diff_sq_zero
#check @SpectralSeq.ahss_ku_rp2_torsion_cert
#print axioms ch4AhssRp2Torsion
#print axioms ch4AhssTorusRank2
```

Attempting to synthesize a spectral-sequence page certificate when
$d_{\mathrm{out}} \circ d_{\mathrm{in}} = [[2]] \cdot [[1]] = [[2]] \neq 0$
fails closed (`NC-13b` Part 2):

```en invalid
-- NC-13b Part 2: d_r ∘ d_r != 0 is rejected by cas_spectral_seq and checkTerm!
theorem badNonZeroDiffSquare :
    IntRing.CohomologyCert 1 1 1 0
      [[IntRing.two]]
      [[IntRing.one]]
      []
      [] := by
  cas_spectral_seq
```
