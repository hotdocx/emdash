<a id="chapter-24"></a>

# 24. Constructive Specialization: Weierstrass Discriminant Bézout, Kummer Biquadratic Coprimality, and the Sharp Genus-1 Hasse Curve RH Bound ($t^2 \le 4q$)

In Chapter 14 ([#chapter-14](#chapter-14)) and Chapter 16 ([#chapter-16](#chapter-16)), `WeilTraceCert` (`by cas_lefschetz`) and `StepanovCert` (`by cas_stepanov`) certified concrete elliptic curve point counts over $p \in \{2, 3, 5, 7, 11\}$, while Chapter 21 ([#chapter-21](#chapter-21)) proved the **single-field** odd-$\mathbb{F}_q$ Weierstrass Stepanov multiplicity bound $2\lvert S_{\mathrm{sq}}\rvert \le \frac{3q+3}{2}$ (`universal_odd_char_weierstrass_stepanov_bound`), which yields linear $O(q)$ slope over a single field prior to extension-tower amplification.

In `AlgebraicGeometry.SharpGenus1HasseCurveRH` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0 LOC` TCB delta), we complete the **sharp genus-1 Hasse curve Riemann Hypothesis** $t^2 \le 4q$ ($t := q + 1 - \#E(\mathbb{F}_q)$, [Hasse 1936](#ref-hasse-1936); [Weil 1949](#ref-weil-1949); @stacks[03W2]; @stacks[03W4]; @ega[III.2.4]) via **explicit Weierstrass–Kummer biquadratic algebra and Jordan–von Neumann parallelogram degree induction**:

1. **Universal Weierstrass Discriminant Bézout & Kummer Coprimality (`discriminant_bezout_identity`, `kummer_B2_coprimality_identity`, `kummer_affine_sum_identity`)**: Proved symbolically over **arbitrary** commutative rings `CommRing1 R`;
2. **Parallelogram Degree Calculus $\to$ Sharp Genus-1 Hasse Bound (`NonsingularOddFqEllipticKummer1`, `endPairing_zsmul_bilin`, `deg_linear_comb_frob_eq`, `sharp_genus1_hasse_trace_sq_le_four_q`, `odd_trace_hasse_sharpening`)**: Deriving $\mathbb{Z}$-bilinearity of $\langle u, v\rangle := \deg(u + v) - \deg(u) - \deg(v)$ and $\deg([a]\cdot 1 - [b]\cdot\pi) = a^2 - abt + b^2 q \ge 0$ purely by $\mathbb{Z}$-induction from the `Nat` parallelogram law—**without** pre-assuming the quadratic form!—and evaluating at $(a, b) = (t, 2)$ to prove **$t^2 \le 4q$** (plus $t^2 + 3 \le 4q$ whenever $t$ is odd);
3. **Certified Curve Witnesses & Singular/Non-Parallelogram Refutations (`ordinaryF3Sharp_attains_odd_hasse_equality`, `singular_nodal_and_cuspidal_disc_zero`, `non_parallelogram_violates_hasse_bound`, `NC-24c` Part 1)**.

---

**Scope of the bound.** Section 24.2 assumes the specified
degree law and the rest of the structure on endomorphisms.
It derives the inequality from those inputs. To use the result
for a particular elliptic curve one must realize the structure
for that curve. The separate concrete witnesses test instances.

## 24.1 Weierstrass Discriminant Bézout Identity and Kummer Biquadratic Coprimality over `CommRing1`

<!-- evidence:VOL2-CH24-WEIERSTRASS-BEZOUT-AND-KUMMER-BIQUADRATICS -->

Over **any** commutative ring `R : CommRing1` and short Weierstrass cubic $f(x) = x^3 + Ax + B$ (`weierstrassCubicEval`) with derivative $f'(x) = 3x^2 + A$ (`weierstrassDeriv`) and discriminant core $\Delta_{\mathrm{core}} := 4A^3 + 27B^2$ (`weierstrassDiscCore`):

1. **Universal Discriminant Bézout Identity & Simple-Root Separability (`discriminant_bezout_identity`, `nonsingular_no_double_root`)**:
   Direct polynomial ring arithmetic proves identically for all $A, B, x \in R$:
   $$-(18Ax - 27B)\,f(x) + (6Ax^2 - 9Bx + 4A^2)\,f'(x) = 4A^3 + 27B^2!$$
   Consequently, whenever $4A^3 + 27B^2 \in R^\times$ (`RingUnitWitness`), $f(r) = 0$ and $f'(r) = 0$ yield `Empty` (`nonsingular_no_double_root`)!
2. **Kummer Biquadratic Forms & Duplication Coprimality (`kummerB0`, `kummerB1`, `kummerB2`, `kummer_B2_coprimality_identity`, `kummer_duplication_coprime`, `kummer_affine_sum_identity`)**:
   Defining homogeneous Kummer biquadratic polynomials $B_0, B_1, B_2$ for $x(P + Q)$ and $x(P - Q)$ on $\mathbb{P}^1$, we prove the affine chord-and-tangent sum/difference identity $(x_1 - x_2)^2\bigl(B_1(x_1,1;x_2,1) - (x_1 + x_2)B_0(x_1,1;x_2,1)\bigr) = 2\bigl(f(x_1) + f(x_2) - (x_1 - x_2)^2(x_1 + x_2)\bigr)$ (`kummer_affine_sum_identity`) and the diagonal duplication identity:
   $$B_2(r, 1; r, 1) + 8r\,f(r) = \bigl(f'(r)\bigr)^2!$$
   Combined with `discriminant_bezout_identity`, $f(r) = 0$ and $B_2(r,1;r,1) = 0$ force $(f'(r))^2 = 0$, contradicting $4A^3 + 27B^2 \in R^\times$ (`kummer_duplication_coprime`).

---

## 24.2 From the `Nat` Parallelogram Law to $\mathbb{Z}$-Bilinearity and Sharp $t^2 \le 4q$ (`@stacks[03W2]`)

<!-- evidence:VOL2-CH24-PARALLELOGRAM-BILINEARITY-AND-SHARP-HASSE-BOUND -->

To state exact geometric scope with complete transparency: `NonsingularOddFqEllipticKummer1` packages an abelian endomorphism ring carrier `EndCar` equipped with identity $1$, $q$-power Frobenius $\pi$ ($q \ge 3$), point count $N_1 = \#E(\mathbb{F}_q)$, non-negative degree map $\deg : \mathrm{EndCar} \to \mathbb{N}$ ($\deg(0) = 0$, $\deg(1) = 1$, $\deg(\pi) = q$), separability $\deg(1 - \pi) = N_1$, and the **`Nat`-valued Jordan–von Neumann parallelogram law**:
$$\deg(u + v) + \deg(u - v) = 2\deg(u) + 2\deg(v)$$
(**without** assuming bilinearity or the quadratic formula $a^2 - abt + b^2 q$ in the structure!). From this parallelogram law alone:

1. **Constructive $\mathbb{Z}$-Bilinearity & Quadratic Frobenius Degree (`endPairing`, `endPairing_zsmul_bilin`, `deg_linear_comb_frob_eq`)**:
   Defining $\langle u, v\rangle := \deg(u + v) - \deg(u) - \deg(v) \in \mathbb{Z}$ (`SignedInt`), three-variable parallelogram combination (`ek_para_add2`) proves additivity $\langle u_1 + u_2, v\rangle =_{\mathbb{Z}} \langle u_1, v\rangle + \langle u_2, v\rangle$ (`endPairing_add_left`), symmetry, negation, and full $\mathbb{Z}$-bilinearity `endPairing_zsmul_bilin`. Since $\langle 1, \pi\rangle = \deg(1) + \deg(\pi) - \deg(1 - \pi) = q + 1 - N_1 =: t$ (`frobTraceSint`), expanding $\frac{1}{2}\langle [a]\cdot 1 - [b]\cdot\pi, [a]\cdot 1 - [b]\cdot\pi\rangle$ proves **`deg_linear_comb_frob_eq`**:
   $$\deg([a]\cdot 1 - [b]\cdot\pi) =_{\mathbb{Z}} a^2 - a b t + b^2 q \ge 0!$$
2. **Sharp Genus-1 Hasse Bound & Odd-Trace Sharpening (`sharp_genus1_hasse_trace_sq_le_four_q`, `odd_trace_hasse_sharpening`, `ordinaryF3Sharp_attains_odd_hasse_equality`)**:
   Substituting $a = t$ and $b = 2$ yields $0 \le \deg([t]\cdot 1 - [2]\cdot\pi) =_{\mathbb{Z}} t^2 - 2 t^2 + 4q = 4q - t^2$, proving **`sharp_genus1_hasse_trace_sq_le_four_q`**:
   $$t^2 \le_{\mathbb{Z}} 4q \qquad \bigl(\lvert q + 1 - \#E(\mathbb{F}_q)\rvert \le 2\sqrt{q}\bigr)!$$
   Furthermore, when $t = 2k + 1$ is odd, $4q - t^2 \equiv 4q - 1 \not\equiv 0, 1, 2 \pmod 4$, proving **`odd_trace_hasse_sharpening`** ($t^2 + 3 \le_{\mathbb{Z}} 4q$), attained with **exact equality** $(-3)^2 + 3 = 12 = 4 \cdot 3$ on `ordinaryF3SharpCurveWitness` ($q = 3, \#E(\mathbb{F}_3) = 7, t = -3$, `ordinaryF3Sharp_attains_odd_hasse_equality`) alongside `supersingularF3CurveWitness` ($q = 3, \#E(\mathbb{F}_3) = 4, t = 0$) and `ordinaryF5CurveWitness` ($q = 5, \#E(\mathbb{F}_5) = 9, t = -3$, $9 \le 20$).

---

## 24.3 Soundness Controls: Singular Nodal/Cuspidal Cubics & Non-Parallelogram Violation (`NC-24c` Part 1)

<!-- evidence:VOL2-CH24-NC24C1-SINGULAR-CUBICS-AND-NONPARALLELOGRAM -->

- **Singular Nodal & Cuspidal Cubics Violate Discriminant Invertibility (`singular_nodal_and_cuspidal_disc_zero`)**: Over $\mathbb{F}_5$, both the nodal cubic $(A, B) = (2, 2)$ ($y^2 = (x - 1)^2(x + 2)$ at $r = 1$) and the cuspidal cubic $(A, B) = (0, 0)$ ($y^2 = x^3$ at $r = 0$) satisfy $4A^3 + 27B^2 = 0$ with simultaneous vanishing $f(r) = f'(r) = 0$;
- **Dropping Parallelogram Positivity Violates $t^2 \le 4q$ (`nonParallelogramTrace`, `non_parallelogram_violates_hasse_bound`)**: Assigning pseudo-degrees $\deg(1) = 1, \deg(\pi) = 3$ ($q = 3$) and $\deg(1 \pm \pi) = 9$ (violating $9 + 9 = 18 \neq 8$) yields $t = -5$, violating $t^2 \le 4q$ ($25 \le 12 \to \mathrm{Empty}$).

```en
import AlgebraicGeometry.SharpGenus1HasseCurveRH

open HigherAlgebra
open AlgebraicGeometry

-- Sharp genus-1 Hasse curve Riemann Hypothesis bound t^2 <= 4q (0 axioms, 0 Classical.choice):
theorem live_sharp_genus1_hasse_bound (E : NonsingularOddFqEllipticKummer1) :
    sintLe (z5SintMul (frobTraceSint E) (frobTraceSint E))
           (sintOfNat (hnNatMulAux 4 (ekQ E))) :=
  sharp_genus1_hasse_trace_sq_le_four_q E

-- Concrete sharp attainment t^2 + 3 = 12 = 4*3 at q = 3, t = -3:
theorem live_f3_sharp_odd_attainment :
    Prod
      (sintLe
        (sintAdd (z5SintMul (frobTraceSint ordinaryF3SharpCurveWitness) (frobTraceSint ordinaryF3SharpCurveWitness)) (sintOfNat 3))
        (sintOfNat (hnNatMulAux 4 3)))
      (sintEq
        (sintAdd (z5SintMul (frobTraceSint ordinaryF3SharpCurveWitness) (frobTraceSint ordinaryF3SharpCurveWitness)) (sintOfNat 3))
        (sintOfNat (hnNatMulAux 4 3))) :=
  ordinaryF3Sharp_attains_odd_hasse_equality
```

```en invalid
import AlgebraicGeometry.SharpGenus1HasseCurveRH

open HigherAlgebra
open AlgebraicGeometry

-- NC-24c guard: without the parallelogram degree law, trace t = -5 at q = 3 gives
-- t^2 = 25 > 12 = 4q, which is deterministically rejected by the kernel!
theorem invalid_nonparallelogram_hasse_at_q3 :
    sintLe (z5SintMul nonParallelogramTrace nonParallelogramTrace)
           (sintOfNat (hnNatMulAux 4 3)) :=
  ()
```
