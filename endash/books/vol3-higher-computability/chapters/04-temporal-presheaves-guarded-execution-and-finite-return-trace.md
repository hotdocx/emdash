<a id="chapter-4"></a>

# Chapter 4. Temporal Presheaves, Guarded Execution, and Finite-Return Trace

Unbounded while-loops and feedback wires introduce potential non-termination. If a
feedback loop is collapsed naively to an unindexed set of states, an immediate exit and
a silent infinite loop over the singleton carrier $\mathbf{1}$ share the exact same
unlabeled state tower, obscuring observational divergence (@hct[3.10], @hct[3.11]).
In `Computability.FiniteReturnTrace`, we separate **guarded stage evolution** from
**completed finite-return traces**, proving fuel monotonicity, deterministic uniqueness
of outputs over arbitrary $\infty$-groupoids, Joyal–Street–Verity feedback tracing
(@hct[4.2]), and lifting into the Rosolini partiality monad (@hct[3.22]).

> **Alignment Box 4.1 — Guarded `Later`, First-Return Uniqueness, & Divergence Separation (@hct[3.10] / @hct[3.11] / @hct[4.2]).**
>
> - **Informal Flowchart Picture:** Subroutine feedback loops are spliced graphically,
>   leaving termination budgets and non-halting state towers implicit.
> - **Synthetic `endash` Formulation (`Computability.FiniteReturnTrace`, `0` axioms):**
>   Stage families $F : \mathbb{N} \to \mathsf{Grpd}(0)$ (`Computability.TempStage`)
>   carry the guarded shift modality $(\triangleright F)_0 = \mathbf{1}$,
>   $(\triangleright F)_{n+1} = F_n$ (`Computability.Later`) with contractive fixed-point
>   combinator `Computability.guardedFix`. First-return iteration
>   `Computability.stepUntilReturn` satisfies fuel monotonicity
>   (`Computability.stepUntilReturn_mono`) and deterministic value uniqueness
>   (`Computability.stepUntilReturn_unique`), lifting directly into `Computability.Part`
>   via `Computability.evalFirstReturnPart`.
> - **Non-Collapse Soundness Guard (`NC-28a` Part 2):** `Computability.immediateExit`
>   returns at fuel $1$, whereas `Computability.perpetualLoop` has strictly uninhabited
>   return sector (`Computability.perpetualLoop_never_returns : ... -> Empty` and
>   `Computability.perpetualLoop_halts_elim`).

## 4.1 Guarded Stage Families and Contractive Fixed Points

Over discrete clock stages $n : \mathbb{N}$, the **guarded shift modality**
`Computability.Later` delays observation by one tick:

$$
(\triangleright F)(0) := \mathbf{1},
\qquad
(\triangleright F)(m + 1) := F(m).
$$

Every stagewise guarded step $\mathrm{step} : \prod_{n : \mathbb{N}} \bigl(\triangleright F(n) \to F(n)\bigr)$
defines a stage-indexed solution `Computability.guardedFix` unfolding
judgmentally by `rfl` at stage $0$ (`Computability.guardedFix_zero`) and stage $m + 1$
(`Computability.guardedFix_succ`). Uniqueness of the values
for any other solution of those same equations follows by
induction on the stage. At a successor apply the step to the
induction path. This is ordinary recursion over finite stages.
It imposes no productivity condition on an arbitrary program,
and it gives no rule for solving unguarded equations.
<!-- evidence:VOL3-CH4-GUARDED-LATER-FIXPOINT -->

## 4.2 Fuel Monotonicity, Untruncated Output Uniqueness, and Traced Feedback

Given a single-step coalgebra $\mathrm{step} : S \to S + B$ where $\mathrm{inl}(s')$
continues and $\mathrm{inr}(b)$ returns $b : B$, `Computability.stepUntilReturn`
evaluates up to $k$ ticks into $\mathsf{Option}(B)$. Two key invariants hold for
**every** untruncated space $B : \mathsf{Grpd}(0)$:

1. **Fuel Monotonicity (`Computability.stepUntilReturn_mono`):** If budget $k$ returns
   $\mathrm{some}(b)$, then budget $k + d$ also returns $\mathrm{some}(b)$ for all $d : \mathbb{N}$.
2. **Deterministic Value Uniqueness (`Computability.stepUntilReturn_unique`):** If
   budgets $k_1$ and $k_2$ return $\mathrm{some}(b_1)$ and $\mathrm{some}(b_2)$, then
   evaluating both at common budget $k_1 + k_2 = k_2 + k_1$ proves $b_1 =_B b_2$.

Combining `Computability.stepUntilReturn` with Chapter 1's `Computability.extractCanonicalHit`
lifts $\mathrm{step}$ into a partial map $S \to \mathsf{Part}(B)$
(`Computability.evalFirstReturnPart`), separates immediate exit from perpetual looping
(`Computability.perpetualLoop_never_returns`), and yields the Joyal–Street–Verity
coproduct feedback operator `Computability.traceFeedback` certified on triangular sums
via `by cas_trace` (`Computability.feedbackLoop_cert`).
<!-- evidence:VOL3-CH4-FINITE-RETURN-TRACE -->

```en
import Computability.FiniteReturnTrace

namespace Vol3.Ch4

theorem exit_vs_loop_separation :
    Prod
      (Computability.stepUntilReturn Computability.immediateExit 1 tt = Option.some tt)
      ((Sigma (k : Nat),
          Computability.stepUntilReturn Computability.perpetualLoop k tt = Option.some tt) -> Empty) :=
  (Computability.immediateExit_halts_one, Computability.perpetualLoop_never_returns)

theorem feedback_triangular_six :
    Computability.triSumSixAtFuel 8 = Option.some 21 := rfl

end Vol3.Ch4
```
