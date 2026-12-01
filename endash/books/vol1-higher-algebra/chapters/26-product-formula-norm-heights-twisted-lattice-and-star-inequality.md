<a id="chapter-26"></a>

# 26. Exact Rational Product Formula, Choice-Free Norm-Witness `HeightLe`, `TwistedLattice1`, and Sernau's `star_inequality`

In classical Lean 4 (`Heights.lean:30-49` of [Sernau 2026](#ref-sernau-grh)), adelic height inequalities `HeightLe` over algebraic numbers are defined using Steinitz/Zorn non-constructive field isomorphisms `ℂ ≃+* PadicAlgCl l` (relying heavily on `Classical.choice`). Yet every height comparison actually consumed in `TwistedLattice.lean` and `MainInequality.lean` factors through the **rational field norm** $N_{K/\mathbb{Q}}(\alpha) \in \mathbb{Q}^\times$ and the **elementary logarithmic product formula over $\mathbb{Q}^\times$**!

In `HigherAlgebra.ConstructiveHeightsTwistedLattice` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0 LOC` TCB delta), we eliminate $\overline{\mathbb{Q}}_l$ and Steinitz field isomorphisms completely, formulating a **100% choice-free norm-witness adelic height and twisted-lattice calculus** (@ha[1.2.2.7], @kerodon[019Z], @rh[Reduction.Lattices.Heights], @rh[Reduction.Lattices.TwistedLattice], @rh[Reduction.MainInequality]):

1. **Exact Rational Logarithmic Product Formula (`log_product_formula`, @rh[Reduction.Lattices.Heights])**: Proving $\log^{(j)}\lvert q\rvert_\infty + \sum_{p \le M,\,p\text{ prime}} \log^{(j)}\lvert q\rvert_p =_{\mathbb{Q}} 0$ for every nonzero $q \in \mathbb{Q}^\times$ (`ExactRat1`) with $\lvert\mathrm{num}(q)\rvert, \mathrm{den}(q) \le M$;
2. **Choice-Free Norm-Witness `HeightLe` Calculus (`HeightLe`, `HeightLe_nonneg_of_one`, `HeightLe_neg_le_of_norm_map_le`)**: Witnessing adelic height bounds directly via rational norms $q \in \mathbb{Q}^\times$ of degree $n = \mathrm{nPred} + 1 \ge 1$ and proving `HeightLe_nonneg_of_one` directly from `log_product_formula`;
3. **Adelic `TwistedLattice1` & Sernau's Main Inequality (`covolume_add_index_nonneg`, `integral_forms_long`, `star_inequality`, @rh[Reduction.MainInequality])**: Proving $D.m \cdot D.\mathrm{totalRemainder} \le_{\mathbb{Q}} D.f \cdot D.a \cdot (D.\mathrm{logB})^5$ on one shared family $y : \mathrm{Fin}\ n \to \mathrm{targetForms}$ satisfying $d_t \le 2n \le 2 d_t$ ([Bost 1996](#ref-bost-slopes); [Sernau 2026](#ref-sernau-grh)).

---

## 26.1 Exact Rational `log_product_formula` and Choice-Free Norm-Witness `HeightLe`

<!-- evidence:VOL1-CH26-LOG-PRODUCT-FORMULA-AND-NORM-HEIGHTS -->

1. **Prime-Factorization Logarithm & Exact Product Formula over $\mathbb{Q}^\times$ (`exactNatFactorLog`, `exactNatFactorLog_mul`, `ratArchLog`, `padicNormLog`, `sumPadicNormLogBelow`, `log_product_formula`)**:
   Using [Chapter 25](#chapter-25)'s Bézout-free $p$-adic valuation additivity $v_p(ab) = v_p(a) + v_p(b)$, `exactNatFactorLog j m` $= \sum_{p \le m,\,p\text{ prime}} v_p(m)\,\mathrm{ratLogNat}\ j\ p$ satisfies exact multiplicativity `exactNatFactorLog_mul`. For any $q = (\mathrm{num}, d_0) : \mathrm{ExactRat1}$ with $\lvert\mathrm{num}\rvert \ge 1$ and $\lvert\mathrm{num}\rvert, d_0 + 1 \le M$, summing `padicNormLog j p q` $= \bigl(v_p(d_0 + 1) - v_p(\lvert\mathrm{num}\rvert)\bigr)\mathrm{ratLogNat}\ j\ p$ across primes $p \le M$ cancels `ratArchLog j q` identically (`Heights.lean:53`):
   $$\mathrm{ratArchLog}\ j\ q + \mathrm{sumPadicNormLogBelow}\ j\ M\ q =_{\mathbb{Q}} 0!$$
2. **Norm-Witness `HeightLe` Calculus (`HeightLe`, `HeightLe_mono`, `HeightLe_of_mul_le`, `HeightLe_of_le`, `HeightLe_inv_const`, `HeightLe_mul`, `HeightLe_pow`, `HeightLe_nonneg_of_one`, `HeightLe_neg_le_of_norm_map_le`)**:
   Packaging an adelic bound family `AdelicLogFamily1` via a degree $n = \mathrm{nPred} + 1 \ge 1$ rational norm witness $q \in \mathbb{Q}^\times$ whose archimedean and prime-place logarithms are bounded by $n \cdot e_\infty$ and $n \cdot e_p$, `HeightLe_nonneg_of_one` invokes `log_product_formula` directly at $q = 1$ to prove $0 \le_{\mathbb{Q}} e_\infty + \sum_{p \le M,\,p\text{ prime}} \max(0, e_p)$—with **zero** `Classical.choice`!

---

## 26.2 Adelic `TwistedLattice1`, `covolume_add_index_nonneg`, and Sernau's `star_inequality`

<!-- evidence:VOL1-CH26-TWISTED-LATTICE-AND-STAR-INEQUALITY -->

1. **Gram Determinant Factorization & Twisted Lattice Nonnegativity (`TwistedLattice1`, `CovolumeLe`, `IndexLe`, `heightLe_pow_mul_det_gram`, `covolume_add_index_nonneg`)**:
   For a rank-$n'$ adelic twisted lattice `TwistedLattice1` (`TwistedLattice.lean:109-509`), combining the Hadamard archimedean Gram upper bound, prime-by-prime local lattice index shifts $2\delta_p$, and `HeightLe_nonneg_of_one` proves **`covolume_add_index_nonneg`**:
   $$0 \le_{\mathbb{Q}} c + 2\delta + n'\bigl(b_{\mathrm{short}} + b_{\mathrm{denom}}\bigr) + b_{\mathrm{volume}}!$$
2. **Integral Forms Lower Bound & `star_inequality` (`integral_forms_long`, `StarInequalityData1`, `star_inequality`)**:
   Evaluating both Theorem B's prime-remainder upper envelope (`remUpperOnY`, contributing $-n \cdot m \cdot \mathrm{totalRemainder} + d_t \cdot \mathrm{errB}$) and Theorem C's Siegel–Weil covolume-plus-index lower bound (`integral_forms_long`, contributing $+n \cdot c_{\mathrm{rem}}$) on **one shared linearly independent family** $y : \mathrm{Fin}\ n \to \mathrm{targetForms}$ with rank window $d_t \le 2n$ and $n \le d_t$, cancelling $n \ge 1$ via $d_t \le 2n$ proves **`star_inequality`** (`MainInequality.lean:87`):
   $$D.m \cdot D.\mathrm{totalRemainder} \le_{\mathbb{Q}} D.f \cdot D.a \cdot (D.\mathrm{logB})^5!$$

---

## 26.3 Soundness Controls: Omitted-Prime Product-Formula Failure & Rank-Share Collapse (`NC-24b` Part 2)

<!-- evidence:VOL1-CH26-NC24B2-OMITTED-PRIME-AND-RANK-SHARE-ZERO -->

- **Omitting Prime $p = 2$ Breaks `log_product_formula` (`sumOddPadicNormLogBelow`, `omitted_prime_two_breaks_product_formula`)**: On $q = \frac{1}{2}$ (`ratHalf`), omitting the prime $p = 2$ leaves only odd primes (`sumOddPadicNormLogBelow 0 2 ratHalf = 0`), so $\mathrm{ratArchLog}\ 0\ (1/2) + 0 = -\frac{2}{3} \neq_{\mathbb{Q}} 0$ (`-> Empty`);
- **Zero Rank Share $n = 0 < d_t / 2$ Breaks `star_inequality` Cancellation (`rank_share_zero_breaks_star_division`)**: When the rank hypothesis $d_t \le 2n$ is dropped ($n = 0, d_t = 2$), the pre-divided inequality $0 \cdot 100 \le_{\mathbb{Q}} 2 \cdot 1$ holds trivially while the divided conclusion $100 \le_{\mathbb{Q}} 1$ is refuted (`-> Empty`).

```en
import HigherAlgebra.ConstructiveHeightsTwistedLattice

open HigherAlgebra

-- Exact rational logarithmic product formula on q = -6/5 = ((0, 6), 4) at M = 6 for ALL j:
theorem live_product_formula_neg_six_fifths (j : Nat) :
    Req1 (ratAdd (ratArchLog j ((0, 6), 4)) (sumPadicNormLogBelow j 6 ((0, 6), 4))) ratZero :=
  log_product_formula j 6 ((0, 6), 4) (Nat.le_refl 6) ()

-- Sernau's Main Inequality (`star_inequality`, 0 axioms, 0 Classical.choice):
theorem live_sernau_star_inequality
    (j : Nat)
    (rp : StarRatParams1)
    (dp : StarDimParams1)
    (lc : StarLatticeCtx1)
    (D : StarInequalityData1 j rp dp lc) :
    Rle1 (ratMul rp.m rp.totalRemainder)
         (ratMul (ratMul rp.f rp.a) (ratPow5 rp.logB)) :=
  star_inequality j rp dp lc D
```

```en invalid
import HigherAlgebra.ConstructiveHeightsTwistedLattice

open HigherAlgebra

-- NC-24b guard: omitting p = 2 on q = 1/2 yields -2/3 != 0, violating the product formula!
theorem invalid_omitted_prime_two_product_formula :
    RatLe ratZero (ratAdd (ratArchLog 0 ratHalf) (sumOddPadicNormLogBelow 0 2 ratHalf)) :=
  ()
```
