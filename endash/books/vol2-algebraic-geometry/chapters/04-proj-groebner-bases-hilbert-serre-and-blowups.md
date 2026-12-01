<a id="chapter-4"></a>

# Chapter 4. Graded $\mathrm{Proj}\,S_\bullet$, LCF Gröbner Hilbert–Serre Polynomials (`by cas_hilbert`), and Blowups

In projective algebraic geometry ([Grothendieck–Dieudonné 1960–1967](#ref-ega),
@ega[II.2.6], @ega[II.8.1], @ega[III.5.2]; [Hartshorne 1977](#ref-hartshorne), I §7),
every closed subscheme $X = \mathrm{Proj}(S / I) \subseteq \mathbb{P}^N_k$ cut out
by a homogeneous ideal $I = \langle f_1, \dots, f_r \rangle \subseteq k[x_0, \dots, x_N]$
carries a discrete numerical fingerprint—its **graded Hilbert function**
$HF_{S/I}(d) := \dim_k (S/I)_d$ and asymptotic **Hilbert–Serre polynomial**
$HP_{S/I}(d) = \sum_{j=0}^{\dim X} c_j \binom{d}{j}$, encoding projective dimension
$\dim X$, projective degree $\deg X = c_{\dim X}$, and **arithmetic genus**
$p_a(X) = (-1)^{\dim X}(HP_X(0) - 1)$.

Computing $HP_{S/I}(d)$ for non-complete-intersection varieties such as the
**twisted cubic curve** $T \subset \mathbb{P}^3$ requires **Buchberger's Gröbner
basis algorithm** to compute the full initial monomial ideal $\mathrm{in}_\prec(I)$—an
algorithm where skipping a single S-polynomial reduction silently corrupts both
degree and genus! In this chapter (`src/cas/hilbert_proj_ag.ts`,
`src/stdlib/hilbert_ag_bridge.ts`, and `AlgebraicGeometry.ProjHilbertZeta`), we
introduce **`by cas_hilbert`** (`GradedAlg.HilbertCert`), verifying homogeneous
Gröbner bases and Hilbert–Serre polynomials across `endash`'s **`0 LOC` TCB-delta,
`0`-axiom, `0`-`native_decide` LCF boundary**.

> **Alignment Box 4.1 — Multi-Source Synthesis: Macaulay's Theorem, Hilbert–Serre, & Rees Blowups (@ega[II.2.6], @ega[II.8.1], @ega[III.5.2] / @stacks[00JV] / @stacks[0B9T] / @stacks[01OF] / @mathlib[AlgebraicGeometry.ProjectiveSpectrum.Basic] / @mathlib[AlgebraicGeometry.Blowup]).**
>
> - **Classical Unverified CAS vs. Uncertified `native_decide`:**
>   Computer algebra systems (Macaulay2, Singular) compute Gröbner bases and
>   Hilbert polynomials rapidly without proof terms, whereas naive formalization
>   either restricts to single hypersurfaces or trusts native code generation.
> - **Zero-Redex LCF Kernel Verifier in `endash` (`GradedAlg.HilbertCert`, `0` axioms):**
>   Given `(nVars, gens, hfPrefix, hpCoeffs, projDim, projDeg, arithGenus)`, the
>   untrusted solver `computeProjectiveHilbertCertData` computes a primitive
>   integer-cleared `degrevlex` Gröbner basis $G$, transition matrices $(D_L, L)$
>   and $(D_B, B)$, and Buchberger S-pair quotient representations, and
>   `GradedAlg._haVerifyHilbertPacked` verifies inside `src/check.ts` (`208 ms`
>   across all 6 canonical varieties!):
>   1. **Homogeneity & Ideal Equality:** $D_L \cdot G = L \cdot F$ and $D_B \cdot F = B \cdot G$
>      with $D_L, D_B > 0$ (`⟨G⟩ = ⟨F⟩` over $\mathbb{Q}[x_0, \dots, x_{n-1}]$);
>   2. **Buchberger S-Pair Completeness:** For every $i < j$,
>      $D_{ij} \cdot S_{\mathbb{Z}}(g_i, g_j) = \sum_k q_{ijk} g_k$ with strict
>      `degrevlex` bound $\exp(t) + \mathrm{LM}(g_k) \prec \mathrm{lcm}(\mathrm{LM}(g_i), \mathrm{LM}(g_j))$,
>      certifying $\mathrm{in}_\prec(I) = \langle \mathrm{LM}(G) \rangle$;
>   3. **Macaulay Inclusion–Exclusion & Hilbert–Serre Window:** Exact agreement of
>      $HF_{S/\langle \mathrm{LM}(G) \rangle}(d)$ with `hfPrefix` for $d = 0..4$
>      and with $\sum_{k=0}^{\dim X} c_k \binom{d}{k}$ across $n + 1$ consecutive
>      post-regularity degrees $d \ge \deg(\mathrm{lcm}\,\mathrm{LM}(G))$!
> - **Anti-Forgery Soundness Controls (`NC-18b` Part 3a–c):**
>   `declareTheorem` and `by cas_hilbert` deterministically reject non-homogeneous
>   ideals ($x_0^2 - x_1$), incomplete non-Gröbner bases (`[x_1^2 - x_0 x_2, x_1 x_2 - x_0 x_3]`
>   missing the S-pair remainder $x_2^2 - x_1 x_3$!), and forged genera ($p_a = 0$
>   claimed for the $p_a = 1$ elliptic cubic)!

## 4.1 Certified Projective Varieties: Elliptic vs. Twisted Cubics and Bézout

<!-- evidence:VOL2-CH4-GROEBNER-MACAULAY-HILBERT-SERRE -->

<!-- evidence:VOL2-CH4-ELLIPTIC-VS-TWISTED-CUBIC-AND-BEZOUT -->

Across `GradedAlg.*_cert` and `AlgebraicGeometry.*_hilbert_cert`, `by cas_hilbert`
kernel-certifies six classic projective schemes (@vol0[chapter-31], @vol1[chapter-12]):

| Projective Scheme $X \subseteq \mathbb{P}^{n-1}$ | Homogeneous Ideal $I$ | Certified $HF(0..4)$ | Certified $HP_X(d)$ | $(\dim, \deg, p_a)$ |
| --- | --- | --- | --- | --- |
| Projective plane $\mathbb{P}^2$ | $\langle\rangle \subset k[x_0, x_1, x_2]$ | $[1, 3, 6, 10, 15]$ | $\binom{d+2}{2}$ | $(2, 1, 0)$ |
| Smooth conic $C \subset \mathbb{P}^2$ | $\langle x_0 x_2 - x_1^2 \rangle$ | $[1, 3, 5, 7, 9]$ | $2d + 1$ | $(1, 2, 0)$ |
| **Elliptic cubic $E \subset \mathbb{P}^2$** | $\langle x_0^2 x_2 - x_1^3 - x_1 x_2^2 \rangle$ | $[1, 3, 6, 9, 12]$ | **$3d$** | **$(1, 3, 1)$** |
| **Twisted cubic $T \subset \mathbb{P}^3$** | $\langle x_0 x_2 - x_1^2,\; x_1 x_3 - x_2^2,\; x_0 x_3 - x_1 x_2 \rangle$ | $[1, 4, 7, 10, 13]$ | **$3d + 1$** | **$(1, 3, 0)$** |
| Bézout $C \cap L \subset \mathbb{P}^2$ | $\langle x_0 x_2 - x_1^2,\; x_1 - x_2 \rangle$ | $[1, 2, 2, 2, 2]$ | $2$ | $(0, 2, 1)$ |
| **Blowup $\mathrm{Bl}_{(0,0)}\mathbb{A}^2$** | $\langle x_0 u_1 - x_1 u_0 \rangle$ | $[1, 4, 9, 16, 25]$ | **$(d + 1)^2$** | $(2, 2, 0)$ |

Notice how `GradedAlg.HilbertCert` captures the post-regularity threshold on the
elliptic plane cubic $E$: at $d = 0$, $HF_E(0) = 1$, whereas for all $d \ge 3$,
$HF_E(d) = 3d = HP_E(d)$ with constant term $HP_E(0) = 0$, certifying arithmetic
genus **$p_a(E) = -(0 - 1) = 1$** (`elliptic_cubic_p2_hilbert_cert`) and cleanly
distinguishing $E$ from the degree-$3$, genus-$0$ space twisted cubic $T \subset \mathbb{P}^3$
(`twisted_cubic_p3_hilbert_cert`, $HP_T(d) = 3d + 1$, $p_a(T) = 0$, matching
Chapter 3's $g(\mathbb{P}^1) = 0$!).

## 4.2 Rees Algebra Blowup of $\mathbb{A}^2$ at the Origin

<!-- evidence:VOL2-CH4-BLOWUP-A2-REES-HILBERT -->

<!-- evidence:VOL2-CH4-NC18B3-HILBERT-ANTIFORGERY -->

Blowing up $\mathbb{A}^2 = \mathrm{Spec}\,k[x_0, x_1]$ at $\mathfrak{m} = (x_0, x_1)$
(@ega[II.8.1] / @stacks[01OF] / @mathlib[AlgebraicGeometry.Blowup]) forms
$\mathrm{Bl}_{(0,0)}\mathbb{A}^2 = \mathrm{Proj}\bigl(\bigoplus_{d \ge 0} \mathfrak{m}^d\bigr) \subset \mathbb{A}^2 \times \mathbb{P}^1$,
cut out by the Rees syzygy $x_0 u_1 - x_1 u_0 = 0$. `blowup_a2_origin_rees_hilbert_cert`
certifies $HF(d) = (d + 1)^2$ (`[1, 4, 9, 16, 25]`) and binomial coefficients
$[1, 3, 2]$ ($1\binom{d}{0} + 3\binom{d}{1} + 2\binom{d}{2} = (d + 1)^2$, matching
a smooth quadric $\mathbb{P}^1 \times \mathbb{P}^1 \subset \mathbb{P}^3$).

```en
import Cat.SpectralSeq

-- Live LCF Groebner & Hilbert–Serre certification (`by cas_hilbert`) of the p_a = 1
-- elliptic plane cubic (HP(d) = 3d) vs. the p_a = 0 twisted cubic in P^3 (HP(d) = 3d + 1):
theorem ch4_live_elliptic_cubic_pa1 :
    GradedAlg.HilbertCert
      3
      [[(Int.ofNat 1, [2, 0, 1]), (Int.negSucc 0, [0, 3, 0]), (Int.negSucc 0, [0, 1, 2])]]
      [1, 3, 6, 9, 12]
      [Int.ofNat 0, Int.ofNat 3]
      1
      3
      (Int.ofNat 1) := by
  cas_hilbert

theorem ch4_live_twisted_cubic_p3_pa0 :
    GradedAlg.HilbertCert
      4
      [
        [(Int.ofNat 1, [1, 0, 1, 0]), (Int.negSucc 0, [0, 2, 0, 0])],
        [(Int.ofNat 1, [0, 1, 0, 1]), (Int.negSucc 0, [0, 0, 2, 0])],
        [(Int.ofNat 1, [1, 0, 0, 1]), (Int.negSucc 0, [0, 1, 1, 0])]
      ]
      [1, 4, 7, 10, 13]
      [Int.ofNat 1, Int.ofNat 3]
      1
      3
      (Int.ofNat 0) := by
  cas_hilbert
```

```en
-- Live LCF certification of Bezout intersection deg(C ∩ L) = 2 and Bl_{(0,0)} A^2 Rees ideal:
theorem ch4_live_bezout_deg2 :
    GradedAlg.HilbertCert
      3
      [
        [(Int.ofNat 1, [1, 0, 1]), (Int.negSucc 0, [0, 2, 0])],
        [(Int.ofNat 1, [0, 1, 0]), (Int.negSucc 0, [0, 0, 1])]
      ]
      [1, 2, 2, 2, 2]
      [Int.ofNat 2]
      0
      2
      (Int.ofNat 1) := by
  cas_hilbert

theorem ch4_live_blowup_rees :
    GradedAlg.HilbertCert
      4
      [[(Int.ofNat 1, [1, 0, 0, 1]), (Int.negSucc 0, [0, 1, 1, 0])]]
      [1, 4, 9, 16, 25]
      [Int.ofNat 1, Int.ofNat 3, Int.ofNat 2]
      2
      2
      (Int.ofNat 0) := by
  cas_hilbert
```

```en invalid
import Cat.SpectralSeq

-- NC-18b (Part 3c): Claiming arithmetic genus p_a = 0 for the smooth elliptic cubic fails!
theorem bogus_elliptic_cubic_pa0 :
    GradedAlg.HilbertCert
      3
      [[(Int.ofNat 1, [2, 0, 1]), (Int.negSucc 0, [0, 3, 0]), (Int.negSucc 0, [0, 1, 2])]]
      [1, 3, 6, 9, 12]
      [Int.ofNat 0, Int.ofNat 3]
      1
      3
      (Int.ofNat 0) := by
  cas_hilbert
```
