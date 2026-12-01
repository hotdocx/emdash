<a id="chapter-28"></a>

# 28. Spherical Behrend 3-Term-Free Sparsity, `ColengthDvd` DVR/SNF Calculus, and Glued-NbE Controlled Unfolding (`@[simpl_nomatch]` & `#probe`)

To instantiate [Chapter 27](#chapter-27)'s `PrimeSums` correlation without self-interference between distinct prime-place exponents, Sernau's `Existence.lean` adapts **Behrend's spherical 3-term-progression-free construction** ([Behrend 1946](#ref-behrend-1946); [Sernau 2026](#ref-sernau-grh)) to multiplicative orders modulo $\ell^k$, while `Lattices/Colength.lean` bounds submodule index divisibility via [Chapter 21](#chapter-21)'s Smith Normal Form over discrete valuation rings. Simultaneously, Wave 18A equips `endash` with **Glued NbE (`v-glued`)**, **`@[simpl_nomatch]` / `#probe` controlled unfolding**, and **`THEOREM_DATA_PROJECTION` OCaml-extraction hygiene** so large algebraic/analytic proofs elaborate in minutes while preserving canonical `#eval` execution.

In `HigherAlgebra.BehrendSparsityAndColengthDvd` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0` TCB delta over Wave 18A; @vol0[chapter-30], @vol0[chapter-33], @ha[5.2.1.6], @kerodon[01C8], @stacks[00L0], @rh[New.exists_three_term_free], @rh[New.ColengthDvd.relLength_le]), we formalize both constructive pillars together with their sharpness counterexamples (`NC-25a` & `NC-25b` Part 2).

---

## 28.1 Spherical Behrend Convexity, Pigeonhole Slice, and `sparse_bPlaces_of_lte_order`

<!-- evidence:VOL1-CH28-SPHERICAL-BEHREND-AND-LTE-SPARSE-BPLACES -->

1. **Strict Spherical Convexity & Pigeonhole Radius Selection (`behrend_convexity_coord_identity`, `eq_of_add_mul_eq_of_sum_sq_eq`, `exists_sphere_slice_pigeonhole`)**:
   Partitioning the discrete cube $\{0, \dots, H - 1\}^n$ (`cubeVecs n H`) into `n * (H - 1)^2 + 1` squared-norm shells `sphereSlice n H R`, finite pigeonhole maximization (`bestSphereRadius n H`) constructively selects $R^*$ with:
   $$\lvert S_{R^*}\rvert \cdot \bigl(n(H - 1)^2 + 1\bigr) \ge H^n \qquad (\texttt{exists\_sphere\_slice\_pigeonhole}).$$
   For any $u, v, w \in S_R$ and positive integer weights $\alpha, \alpha' \ge 1$ satisfying $(\alpha + \alpha')v_l = \alpha u_l + \alpha' w_l$ (`VecMeanRel`), the exact coordinate identity:
   $$\alpha\alpha'(u_l - w_l)^2 + \bigl((\alpha + \alpha')v_l\bigr)^2 = (\alpha + \alpha')\bigl(\alpha u_l^2 + \alpha' w_l^2\bigr)$$
   sums over $l < n$ on $\sum u_l^2 = \sum v_l^2 = \sum w_l^2 = R$ to force $\sum_l \alpha\alpha'(u_l - w_l)^2 = 0$, hence $u = v = w$ (`eq_of_add_mul_eq_of_sum_sq_eq`)!
2. **Carry-Free Base-$LH$ Digit Extraction & LTE `Sparse` Places (`baseEvalDigits_inj_of_lt`, `exists_spherical_behrend_three_term_free`, `four_pow_not_one_mod_three_pow`, `sparse_bPlaces_of_lte_order`)**:
   Encoding $u \in S_{R^*}$ in base $B = L \cdot H$ (`behrendExponents n H L`) keeps every weighted digit $\alpha u_l + \alpha' w_l \le L(H - 1) < B$ strictly carry-free. Whenever $(LH)^n \le o$, modular congruence $(\alpha + \alpha')e_2 \equiv \alpha e_1 + \alpha' e_3 \pmod o$ lifts to exact `Nat` equality and forces $e_1 = e_2 = e_3$ (`exists_spherical_behrend_three_term_free`), which `sparse_bPlaces_of_lte_order` combines with [Chapter 24](#chapter-24)'s odd-prime Lifting-the-Exponent (`lte_unit_int_odd_prime`, exemplified on $4 \bmod 3^{k+1}$ in `four_pow_not_one_mod_three_pow`).

---

## 28.2 `ColengthDvd` Submodule Calculus, SNF Cokernel Bounds, & `@[simpl_nomatch]` / `#probe`

<!-- evidence:VOL1-CH28-COLENGTH-DVD-SNF-AND-GLUED-NBE-PROBE -->

1. **Choice-Free `ColengthDvd` Calculus & DVR Smith Bound (`ColengthDvd`, `colengthDvd_refl`, `colengthDvd_trans`, `colengthDvd_comap`, `colengthDvd_map`, `colengthDvd_comp`, `colengthDvd_endomorphism_prod`, `pivot_matrix_det_eq`, `dvr_colength_le_val_of_smith`)**:
   Defining $z \text{-colength divisibility}$ `ColengthDvd R V M N z` constructively via $z \cdot N \subseteq M \cap N$, we prove multiplicative transitivity (`colengthDvd_trans`), list-endomorphism product composition (`colengthDvd_endomorphism_prod`), rank-1 pivot determinant `pivot_matrix_det_eq`, and **`dvr_colength_le_val_of_smith`** ($v(d_1) + v(d_2) \le v(z)$ whenever $\det(A) \mid z$, directly consuming [Chapter 21](#chapter-21)'s `smith_det_valuation_eq_coker_length`).
2. **Glued NbE, `@[simpl_nomatch]` / `#probe`, & OCaml Proof/Data Separation (`y49`, `NC-25a`)**:
   Every `def` evaluates in the kernel to a topological-height glued value (`v-glued`) with $O(1)$ same-head speculative congruence and fallback forcing, while `@[simpl_nomatch]` (`quoteGluedWithFilter`) unfolds in `#probe` / `cbn` **only** when constructor arguments trigger an outer `match`, keeping symbolic algebraic expressions clean and keeping `def` = computational data vs. `theorem` = erased `()` (`0` `THEOREM_DATA_PROJECTION` violations across all `.en` modules!).

---

## 28.3 Soundness Controls: Flat-Cube 3-AP & Base-Encoding Carry Overflow (`NC-25b` Part 2)

<!-- evidence:VOL1-CH28-NC25B2-FLAT-CUBE-AND-CARRY-OVERFLOW -->

- **Un-Sliced Flat Cube Admits Nontrivial 3-APs (`flat_cube_admits_three_term_progression`)**: Without restricting to a constant-norm sphere $\sum u_l^2 = R$, `{0, 1, 2}^{n_0 + 1}` always contains $u = (0,\dots,0), v = (1,\dots,1), w = (2,\dots,2)$ satisfying $2 v_l = u_l + w_l$ with $u \neq v$;
- **Base $B \le L(H - 1)$ Suffers Inter-Digit Carry Overflow (`carry_overflow_breaks_base_encoding`)**: Even **on** the sphere $u_0^2 + u_1^2 + u_2^2 = 4$ in $\{0, 1, 2\}^3$ ($H = 3, L = 4$), choosing base $B = 3 \le L(H - 1) = 8$ instead of $LH = 12$ maps distinct sphere vectors $[2,0,0], [0,2,0], [0,0,2]$ to $e_1 = 2, e_2 = 6, e_3 = 18 < 3^3 = 27$ satisfying $(3 + 1)e_2 = 24 = 3 e_1 + 1 e_3$ with $e_1 \neq e_2$!

```en
import HigherAlgebra.BehrendSparsityAndColengthDvd

open CategoryTheory
open AlgebraicGeometry
open HigherAlgebra

-- 1. @[simpl_nomatch] unfolds on concrete constructors while refolding on symbolic variables:
@[simpl_nomatch]
def guardedStep (n m : Nat) : Nat :=
  match n with
  | 0 => m
  | Nat.succ k => Nat.add k m

#probe guardedStep 0 7

-- 2. Pigeonhole sphere slice |S_{R*}| * (n(H - 1)^2 + 1) >= H^n at n = 3, H = 4 (h0 = 3, 0 axioms):
theorem live_behrend_pigeonhole_cube_3_4 :
    Nat.leProp
      (natPow 4 3)
      (hnNatMulAux
        (List.length (sphereSlice 3 4 (bestSphereRadius 3 3)))
        (Nat.succ (hnNatMulAux 3 (natSq 3)))) :=
  exists_sphere_slice_pigeonhole 3 3
```

```en invalid
import HigherAlgebra.BehrendSparsityAndColengthDvd

open HigherAlgebra

-- NC-25a guard: @[irreducible] blocks default definitional unification without explicit `unfold`!
@[irreducible]
def lockedDouble (n : Nat) : Nat := Nat.add n n

theorem invalid_rfl_through_irreducible (x : Nat) : lockedDouble x = Nat.add x x :=
  rfl
```
