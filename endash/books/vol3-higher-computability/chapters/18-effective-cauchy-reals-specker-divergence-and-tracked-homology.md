<a id="chapter-18"></a>

# Chapter 18. Effective Cauchy Reals, Rice–Specker Zero-Test Undecidability, and Tracked Homology

Our closing chapter connects Volume III's synthetic computability and realizability
architecture directly back to Volume 0's certified homological algebra (@vol0[chapter-28],
@vol0[chapter-30]) and Volume I's constructive Cauchy analysis (@vol1[chapter-23]).
Within recursive analysis and $\mathcal{E}\!\mathit{ff}$, real numbers carry explicit
computable approximations and moduli of convergence (@hct[16.3],
@eff[EffectiveTopos.Analysis.Specker]); exact equality with $0$ ceases to be decidable
(`NC-30` Part v), while integral chain complexes over finitely presented modules retain
explicit witnesses for the following matrix equations.

> **Alignment Box 18.1 — Effective Dyadic Cauchy Reals, Zero-Test Obstruction, & Tracked Homology (@hct[16.3] / @eff[EffectiveTopos.Analysis.Specker]).**
>
> - **Classical Recursive Analysis:** Uses Kleene $T$-predicates and classical contradiction
>   to refute computable zero-testing on Cauchy reals.
> - **Synthetic `endash` Formulation (`Realizability.EffectiveAnalysisAlgebra`, `0` axioms):**
>   `Realizability.dyadicJumpNum` transforms any Boolean schedule $b : \mathbb{N} \to \mathbf{2}$
>   into a regular dyadic Cauchy real $r(n)/2^{n+1} \in [0, 1]$ certified at every step by
>   `Realizability.dyadicJump_cauchy_step`. `Realizability.dyadicJump_zero_iff_no_halt`
>   proves `IsZeroDyadicReal` iff $\neg\mathsf{Halts}$ without Markov's Principle, and
>   `Realizability.effective_real_zero_test_obstruction` (`NC-30` Part v) refutes
>   `Realizability.EffRealZeroDecider` (`-> Empty`).
> - **Cross-Volume Homology Bridge (`Algebra.CAS`):** `Realizability.trackedChainBoundary_basisChange`
>   (`by cas_basis_change`) and `Realizability.trackedTorsionCycle_lift_cert` (`by cas_homology`)
>   certify integral chain differentials and torsion cycle lifts inside the same `0`-axiom kernel.

## 18.1 Regular Dyadic Halting-Jump Reals and Undecidability of Real Zero-Testing

Given any step schedule $b : \mathbb{N} \to \mathbf{2}$, `Realizability.dyadicJumpNum`
emits $0$ prior to the first hit $k$, jumps once to $1/2^{k+1}$ when $b(k) = \mathsf{true}$,
and doubles its numerator thereafter so the rational value remains constant at $2^{-(k+1)}$.
By `Realizability.dyadicJump_cauchy_step`, $|r_{m+1} - r_m| \le 2^{-(m+2)}$ holds
unconditionally for *every* $b$. Moreover, `Realizability.dyadicJump_zero_iff_no_halt`
establishes the Markov-free equivalence

$$
\mathsf{IsZeroDyadicReal}\bigl(\mathsf{dyadicJumpNum}(S_{e,x})\bigr)
\ \longleftrightarrow\
\bigl(\mathsf{Halts}(S_{e,x}) \to \bot\bigr),
$$

from which `Realizability.effective_real_zero_test_obstruction` refutes any computable
exact real zero-decider (`EffRealZeroDecider -> Empty`).
<!-- evidence:VOL3-CH18-EFFECTIVE-CAUCHY-ZERO-OBSTRUCTION -->

## 18.2 A boundary matrix and a torsion cycle lift

How can one check a proposed diagonalization without trusting the choice
of row operations? For the matrix $M=\bigl(\begin{smallmatrix}3 & 6 \\ 0 & 6\end{smallmatrix}\bigr)$,
supply two changes of basis and their inverses. The checker evaluates both
inverse equations for each basis and $UMV=\mathrm{diag}(3,6)$.
The cycle lift is a separate linear equation (@vol0[chapter-30]).
The formal witnesses are `Realizability.trackedChainBoundary_basisChange`
and `Realizability.trackedTorsionCycle_lift_cert`.
<!-- evidence:VOL3-CH18-TRACKED-HOMOLOGY-BRIDGE -->

```en
import Realizability.EffectiveAnalysisAlgebra

namespace Vol3.Ch18

theorem cauchy_zero_obstruction_and_snf :
    Prod
      (Realizability.EffRealZeroDecider -> Empty)
      (IntRing.LiftCert 1 [[IntRing.one, IntRing.add IntRing.one IntRing.two]] [[IntRing.one]]) :=
  (Realizability.effective_real_zero_test_obstruction,
   Realizability.trackedTorsionCycle_lift_cert)

end Vol3.Ch18
```
