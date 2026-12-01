<a id="chapter-25"></a>

# 25. Short Sign-Only Proof of Deligne's Arbitrary-Dimension Frobenius Eigenvalue Bound (Weil I & II Modulo Pre-1993 Étale & Weak Lefschetz)

In [Chapter 14](#chapter-14) and [Chapter 24](#chapter-24), we certified concrete genus-1 Frobenius traces (`WeilAlg.WeilTraceCert`) and proved the sharp genus-1 Hasse curve Riemann Hypothesis $t^2 \le 4q$ (`sharp_genus1_hasse_trace_sq_le_four_q`, [Hasse 1936](#ref-hasse-1936); [Weil 1949](#ref-weil-1949)). Deligne's classical arbitrary-dimension proof of the Weil Conjectures ([Deligne 1974/1980](#ref-deligne-weil)) relied on Lefschetz pencils, vanishing cycles, Picard–Lefschetz monodromy, and the Rankin–Selberg $\mathrm{SL}_2$ method.

In `AlgebraicGeometry.DeligneSignOnlyWeilBound` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0` TCB delta over Wave 18A; @vol1[chapter-20], @vol1[chapter-23], @stacks[00OY], @stacks[03W5], @ega[IV.17.16], @sga[4.XIV.3.1], @sga[4.XVII.5.4.3], @sga[4.XVIII.3.1], @sga[4.5.Rapport.3.2], @sga[4.5.Finitude.1.9], @weil[thm_fk404_deligne_weil_conjecture]), we formalize an independently audited, first-principles constructive deduction of Deligne's arbitrary-dimension Frobenius weight bound $\lvert\alpha\rvert \le q^{(w+i)/2}$ and smooth-proper purity $\lvert\alpha\rvert = q^{(w+i)/2}$ inspired by the November 2026 6-page sign-only tridiagonal weak-Lefschetz argument ([Sign-Only Deligne Preprint 2026](#ref-deligne-sign-only-2026)):

> **Provenance & Epistemic Boundary Note**: While `2611.00789v1` is a recent (November 2026) preprint, every algebraic, Cauchy–Schwarz, power-sum, and Gysin sign-cancellation step in `AlgebraicGeometry.DeligneSignOnlyWeilBound` is proved constructively from scratch inside `endash` (`0` axioms, strengthening `lem:tensor` to drop invertibility on $K_k$, verifying characteristic-2 bilinear character unitarity, and covering $d = 1, Y = \varnothing$ in `prop:remainder`). Its geometric input record `Pre1993EtaleAndWeakLefschetzAssumptions` isolates **only genuine pre-1993 classical theorems** ([Grothendieck SGA 1–7](#ref-sga): `SGA 4` XIV/XVII/XVIII, `SGA 4½` Rapport & Finitude; [Stacks](#ref-stacks) Tag `00OY`; [Katz 1993](#ref-katz-1993) Appendix A.3–A.5 — `classical-literature-boundary`, **zero** 2026 bridge hypotheses!).

---

## 25.1 Endomorphism Power-Sum Pole Bound (`lem:tensor`) & All-Characteristic Tridiagonal Parseval (`lem:parseval`)

<!-- evidence:VOL2-CH25-ENDOMORPHISM-POLE-AND-TRIDIAGONAL-PARSEVAL -->

1. **Positive-Multiplicity Power-Sum Eigenvalue Bound Without Invertibility on $K_k$ (`lagrange_power_sum_mode_isolation`, `positive_multiplicity_single_k_bound`, `endomorphism_power_sum_eigenvalue_bound`)**:
   Whenever a sequence of traces $R_{k,n}$ decomposes with **positive integer multiplicities** $m_j \ge 1$ as $\varepsilon_k R_{k,n} = \sum_{j=1}^s m_j \mu_j^n$ (arising from $V^{\otimes k} \oplus K_k$ **without** requiring $F$ to act invertibly on $K_k$, since $0^n = 0$ for $n \ge 1$), Lagrange mode isolation prevents pole cancellation and Bernoulli growth (`archimedean_pow_exceeds_target`) forces $\lvert\alpha\rvert^2 \le_{\mathbb{Q}} q^{2a + c_k/k}$ for all $k \ge 2$, hence $\lvert\alpha\rvert^2 \le_{\mathbb{Q}} q^{2a}$ (`endomorphism_power_sum_eigenvalue_bound`).
2. **All-Characteristic Bilinear Character Kernel Unitarity & Tridiagonal Path Bound (`bilinear_character_kernel_unitary`, `char2_f2_dim2_kernel_unitary_cert`, `char3_f3_dim1_kernel_unitary_cert`, `tridiagonal_path_character_sum_sq_bound`)**:
   On $A = E^d$ ($\lvert E\rvert = Q = q^e$) with dot-product pairing $b(x, y) = \sum_{m=1}^d x_m y_m$, `bilinear_character_kernel_unitary` proves $(K_i K_i^*)_{x,x'} = Q^d \delta_{x,x'}$ in **every** characteristic—including $\operatorname{char} E = 2$ ($E = \mathbb{F}_2, d = 2, Q^d = 4$, `char2_f2_dim2_kernel_unitary_cert`) as well as odd characteristic ($E = \mathbb{F}_3$ over Eisenstein integers $\mathbb{Z}[\zeta_3]$, `char3_f3_dim1_kernel_unitary_cert`)—because $(x - x') \cdot y$ is nondegenerate without dividing by $2$! Inducting along the tridiagonal chain $x^{(1)}, \dots, x^{(k)}$ proves the exact rational square bound **`tridiagonal_path_character_sum_sq_bound`**:
   $$\lvert\mathrm{sum}\rvert^2 \le_{\mathbb{Q}} T^{2k} Q^{d(k+1)}!$$

---

## 25.2 Gysin + Tate-Twist Cancellation (`prop:remainder`) & Deligne's Weight Bound (`thm:main`)

<!-- evidence:VOL2-CH25-GYSIN-REMAINDER-AND-DELIGNE-WEIGHT-BOUND -->

1. **Gysin Weak-Lefschetz Remainder Positivity (`gysin_weak_lefschetz_remainder_trace_positivity`, `gysin_empty_hyperplane_section_cert`, `conic_gm_remainder_trace_cert`)**:
   For $X = U^k$ ($D = dk \ge 2$) and generic bilinear hyperplane section $Y \subset X$, the $(-1)$ Tate twist in the Gysin sequence identifies $H^{D+2+m}_c(X) \cong H^{D+m}_c(Y)(-1)$ (`trX(m + 2) = q^{en} trY(m)`) so all higher-degree trace terms cancel in pairs, while the border surjection $H^{D+1}_c(X) \to H^{D-1}_c(Y)(-1) \to 0$ with kernel $K$ flips the minus sign on $H^{D+1}_c(X)$ into a **plus** sign (`gysin_weak_lefschetz_remainder_trace_positivity`):
   $$(-1)^{D-1}\bigl(q^{en} N_n - M_n^k\bigr) =_{\mathbb{Q}} +\operatorname{Tr}\bigl(F^n \mid H^d_c(U, \mathcal{F})^{\otimes k}\bigr) + \operatorname{Tr}(F^n \mid K),$$
   certified concretely on both $d = 1, Y = \varnothing$ (`gysin_empty_hyperplane_section_cert`) and the smooth affine conic $U \cong \mathbb{G}_m$ (`conic_gm_remainder_trace_cert`, $(q^n - 1)^2 - q^n(q^n - 2) = +1$).
2. **Smooth-Affine Lowest Degree & General Purity (`deligne_smooth_affine_lowest_degree_bound`, `Pre1993EtaleAndWeakLefschetzAssumptions`, `deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`, `pre1993_conic_gm_literature_witness`)**:
   Combining `gysin_weak_lefschetz_remainder_trace_positivity`, `tridiagonal_path_character_sum_sq_bound`, and `endomorphism_power_sum_eigenvalue_bound` proves $\lvert\alpha_U\rvert^2 \le_{\mathbb{Q}} q^{w + d_U}$, and open–closed dévissage plus dual-sheaf Poincaré pairing ($\alpha \beta = q^d$) yields **`deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`** ($\lvert\alpha_X\rvert^2 \le_{\mathbb{Q}} q^{w + i}$ and smooth-proper $\lvert\alpha_X\rvert^2 =_{\mathbb{Q}} q^{w + i}$) modulo **only** `Pre1993EtaleAndWeakLefschetzAssumptions`!

---

## 25.3 Soundness Controls: Signed-Multiplicity Pole Cancellation & Wrong Tate-Twist Sign (`NC-25b` Part 1)

<!-- evidence:VOL2-CH25-NC25B1-SIGNED-MULTIPLICITY-AND-WRONG-TWIST -->

- **Signed Multiplicities $m_1 = +1, m_2 = -1$ Cancel Poles (`signedTwoModePowerSum`, `signed_multiplicity_pole_cancellation_counterexample`)**: If $K_k$ entered with a minus sign ($m_1 = +1, m_2 = -1$) at $\mu_1 = \mu_2 = 3$, then $(+1)3^n + (-1)3^n =_{\mathbb{Q}} 0 \le_{\mathbb{Q}} 1^n$ for all $n$, yet $\mu_1^2 = 9 >_{\mathbb{Q}} 1$ (`9 <=_Q 1 -> Empty`);
- **Omitting the $(-1)$ Tate Twist Factor $q^{en}$ Breaks Higher-Degree Gysin Cancellation (`gysin_wrong_tate_twist_breaks_cancellation`)**: Replacing $q^{en} N_n$ by unweighted $1 \cdot N_n$ at $q^e = 2$ leaves a nonzero residual $(1 - 2)\operatorname{Tr}(F^n \mid H^D_c(Y)) \neq_{\mathbb{Q}} 0$ (`-> Empty`).

```en
import AlgebraicGeometry.DeligneSignOnlyWeilBound

open HigherAlgebra
open AlgebraicGeometry

-- 1. Characteristic-2 bilinear character kernel unitarity K_i K_i^* = 4 I on F_2^2 (0 axioms):
theorem live_char2_f2_dim2_unitary (x x' : F2Vec2) :
    sintEq
      (f2KernelGramEntry x x')
      (if f2Vec2Eqb x x' then sintOfNat 4 else sintZero) :=
  char2_f2_dim2_kernel_unitary_cert x x'

-- 2. Deligne weight upper bound & smooth-proper purity on the inhabited pre-1993 conic witness:
theorem live_deligne_conic_purity :
    Req1
      (@Pre1993EtaleAndWeakLefschetzAssumptions.properAlphaNormSq 1 pre1993_conic_gm_literature_witness)
      (qSignedPow 1 (sintAdd sintZero (sintOfNat 2))) :=
  (deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz 1 pre1993_conic_gm_literature_witness).snd.snd
```

```en invalid
import AlgebraicGeometry.DeligneSignOnlyWeilBound

open HigherAlgebra
open AlgebraicGeometry

-- NC-25b guard: signed multiplicities (+1)*3^n + (-1)*3^n cancel to 0, yet 3^2 = 9 <= 1 is false!
theorem invalid_signed_multiplicity_bound :
    RatLe (ratNatPow (ratOfNat 3) 2) ratOne :=
  ()
```
