<a id="chapter-19"></a>

# 19. Supermodular Lattices, Harder–Narasimhan Filtrations, and Bost's Slope Vanishing Inequality

Chapter 16 established universal Grothendieck $K_0$ groups on exact and triangulated categories (@vol1[chapter-16], @ha[1.2.2.4], @sga[6.IV.2], @stacks[0B0F]). Yet $K_0$ deliberately identifies every extension $[0 \to A \to E \to B \to 0] \implies [E] = [A] + [B]$, collapsing Harder–Narasimhan stability phenomena: two bundles of identical rank and degree can differ radically in their subobject slopes! In Arakelov geometry, vector-bundle moduli (@stacks[0B4S]), and Bost's slope method ([Bost 1996](#ref-bost-slopes); @rh[Formalism.HarderNarasimhan.Statement]), this finer invariant is governed by **supermodular `(rk, deg)` lattices** and **Bost's Slope Vanishing Inequality** (@rh[Formalism.HarderNarasimhan.SlopeIneq]).

In this chapter (`HigherAlgebra.HarderNarasimhanSlopes`, `0` axioms, `0` real-number division axioms), we formalize denominator-free cross-multiplied integer slopes, prove the **exact-sequence slope seesaw**, prove **destabilizing join closure** on `DegSupermodLattice1`, establish **twist-shift invariance** and **concavity of the Harder–Narasimhan polygon**, and prove **Bost's Slope Inequality & Vanishing Theorem** alongside `NC-21b` sharpness witnesses!

---

## 19.1 Cross-Multiplied Slopes, the Exact-Sequence Seesaw, Supermodular Lattices, and HN Concavity

<!-- evidence:VOL1-CH19-SUPERMODULAR-LATTICE-AND-SLOPE-SEESAW -->

Representing signed integers as pairs `SignedInt := Nat × Nat` (`(d_+, d_-)` standing for $d_+ - d_- \in \mathbb{Z}$) and rank–degree pairs as `RankDeg1 := Nat × SignedInt`, the slope inequality $\mu(A) \le \mu(B)$ ($\frac{\deg A}{\mathrm{rk}\,A} \le \frac{\deg B}{\mathrm{rk}\,B}$) is defined without division or `Classical.choice` by cleared cross-multiplication:
$$
\mathrm{slopeLe}\bigl((r_A, d_A),\, (r_B, d_B)\bigr) \;:=\; d_{A,+}\,r_B + d_{B,-}\,r_A \;\le\; d_{B,+}\,r_A + d_{A,-}\,r_B.
$$

1. **Exact-Sequence Slope Seesaw (`ses_slope_seesaw`)**:
   Whenever $0 \to A \to E \to B \to 0$ is additive in rank and degree ($r_E = r_A + r_B$, $\deg E =_{\mathbb{Z}} \deg A + \deg B$), $\mu(A) \le \mu(B)$ implies **both** $\mu(A) \le \mu(E)$ and $\mu(E) \le \mu(B)$!
2. **Supermodular `(rk, deg)` Lattices & Maximal Destabilizing Joins (`DegSupermodLattice1`, `degSupermod_destabilizing_join`)**:
   In any modular rank lattice satisfying degree supermodularity (@rh[Formalism.HarderNarasimhan.Statement], @stacks[0B4S])
   $$
   \mathrm{rk}(A \vee B) + \mathrm{rk}(A \wedge B) = \mathrm{rk}(A) + \mathrm{rk}(B), \qquad \deg(A) + \deg(B) \;\le_{\mathbb{Z}}\; \deg(A \vee B) + \deg(A \wedge B),
   $$
   if $\mu(A) \ge \theta$, $\mu(B) \ge \theta$, and $\mu(A \wedge B) \le \theta$ (semistability of $A \vee B$ against $A \wedge B$), then $\mu(A \vee B) \ge \theta$—closing destabilizing subobjects under lattice join!
3. **Twist Shift Invariance & Concavity of the Harder–Narasimhan Polygon (`twist_shift_preserves_slope_le`, `hnPolygon_two_step_concave`)**:
   Twisting $(r, d) \mapsto (r, d + c \cdot r)$ preserves $\mu(A) \le \mu(B)$ if and only if $\mu(A(c)) \le \mu(B(c))$ (@rh[Formalism.HarderNarasimhan.ShiftInvariance]), and non-increasing successive Harder–Narasimhan slopes $s_1 \ge s_2$ (@rh[Formalism.HarderNarasimhan.HNSlopes]) force polygon concavity $P(0) + P(2) \le_{\mathbb{Z}} 2 P(1)$.

---

## 19.2 Bost's Slope Inequality, Vanishing Criterion, and $K_0$-Invisible Instability (`NC-21b` Part 1)

<!-- evidence:VOL1-CH19-BOST-SLOPE-INEQUALITY-AND-VANISHING -->

<!-- evidence:VOL1-CH19-NC21B1-P1-INSTABILITY-AND-SHARPNESS -->

Given source minimum slope $\mu_{\min}(L)$, target maximum slope $\mu_{\max}(M)$, and archimedean/height defect $\Delta \in \mathbb{Z}$, a **$\Delta$-bounded slope morphism** `BoundedSlopeMor1 muMinL muMaxM delta` (@rh[Formalism.HarderNarasimhan.SlopeIneq]) witnesses that whenever $\varphi : L \to M$ is nonzero (`isNonzero = true`), its image $I$ has positive rank $r_I = r_0 + 1 \ge 1$ satisfying the quotient lower bound $r_I \mu_{\min}(L) \le_{\mathbb{Z}} \deg(I)$ and subobject upper bound $\deg(I) \le_{\mathbb{Z}} r_I(\mu_{\max}(M) + \Delta)$:

- **Bost's Slope Inequality (`bost_slope_inequality`)**: Cancelling positive rank $r_I \ge 1$ yields $\mu_{\min}(L) \le_{\mathbb{Z}} \mu_{\max}(M) + \Delta$ whenever `isNonzero = true`;
- **Bost's Slope Vanishing Theorem (`bost_slope_vanishing`)**: By constructive contraposition, strict slope separation $\mu_{\min}(L) >_{\mathbb{Z}} \mu_{\max}(M) + \Delta$ forces **every** $\Delta$-bounded morphism $\varphi : L \to M$ to vanish identically (`isNonzero = false`)!
- **Soundness Controls (`NC-21b` Part 1)**:
  1. **`o1_plus_om1_same_k0_yet_hn_unstable`**: On $\mathbb{P}^1$, the rank-2 split bundles $\mathcal{O}(1) \oplus \mathcal{O}(-1)$ and $\mathcal{O}(0) \oplus \mathcal{O}(0)$ have **identical rank $2$ and degree $0$** (hence coincide in Chapter 16's $K_0^{\mathrm{glued}}(\mathbb{P}^1) \cong \mathbb{Z} \oplus \mathbb{Z}$!), yet $\mathcal{O}(0) \oplus \mathcal{O}(0)$ is slope-semistable (`o0_plus_o0_isSemistable`) while $\mathcal{O}(1) \oplus \mathcal{O}(-1)$ is strictly HN-unstable via $\mathcal{O}(1) \hookrightarrow \mathcal{O}(1) \oplus \mathcal{O}(-1)$ ($\mu = +1 > 0$)!
  2. **`bost_slope_bound_sharp_on_p1`**: Between $\mu_{\min}(L) = 1$ and $\mu_{\max}(M) = 0$, defect $\Delta = 0$ forces `isNonzero = false` for every morphism, whereas at the critical threshold $\Delta = 1$ (`nonzeroAtCriticalDelta`), `isNonzero = true` is inhabited!

```en
import HigherAlgebra.HarderNarasimhanSlopes

open HigherAlgebra

-- Bost's Slope Vanishing Theorem (`Formalism.HarderNarasimhan.SlopeIneq`, 0 axioms):
-- whenever muMin(L) > muMax(M) + delta, every delta-bounded morphism vanishes!
theorem live_bost_slope_vanishing
    (muMinL muMaxM delta : SignedInt)
    (hGap : sintLt (sintAdd muMaxM delta) muMinL)
    (phi : BoundedSlopeMor1 muMinL muMaxM delta) :
    @BoundedSlopeMor1.isNonzero muMinL muMaxM delta phi = false :=
  bost_slope_vanishing muMinL muMaxM delta hGap phi

-- NC-21b Part 1: O(1) + O(-1) has the exact same (rk, deg) = (2, 0) as O(0) + O(0),
-- yet provably refutes slope semistability:
theorem live_o1_plus_om1_unstable (h : IsSemistableSplit2P1 bundleO1PlusOm1) : Empty :=
  o1_plus_om1_same_k0_yet_hn_unstable.snd.snd.snd h
```

```en invalid
import HigherAlgebra.HarderNarasimhanSlopes

open HigherAlgebra

-- NC-21b guard: O(1) + O(-1) contains destabilizing summand O(1) of slope 1 > 0,
-- so claiming semistability reduces the first inequality to `Nat.leProp 3 1 = Empty`!
theorem invalid_o1_plus_om1_semistable : IsSemistableSplit2P1 bundleO1PlusOm1 :=
  ((), ())
```
