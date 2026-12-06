<a id="chapter-8"></a>

# Chapter 8. Observation-Shape Diagonals: $\Sigma^0_1$ Point Halting, Rice's Theorem, and $\Pi^0_2$ Totality

In classical textbooks, undecidability of the halting problem and Rice's theorem are
routinely presented as proofs by contradiction using the Law of Excluded Middle (`LEM`):
one assumes a classical oracle exists and branches non-constructively on whether a
program halts. Even more subtly, reducing general semantic properties to halting via a
gate program requires Markov's Principle in the reverse direction ($\neg\neg\mathsf{Halts} \to \mathsf{Halts}$)
unless one diagonalizes directly via self-specialization!

In `Computability.HigherHalting`, we prove **all four foundational undecidability and
hierarchy separation theorems in pure constructive type theory** (`0` axioms, `0` `LEM`,
`0` Markov's Principle), organized by the **observation shape** $L$ (@hct[8.2],
@hct[8.5], @eff[EffectiveTopos.Computability.Halting]):

1. **Shape $L = \mathbf{1}$ ($\Sigma^0_1$ Point Halting):** Refutation of any total
   computable halting decider (`Computability.computable_halting_decider_obstruction : TotalHaltingDeciderCode -> Empty`).
2. **Purely Intuitionistic Rice's Theorem:** Direct self-specializing refutation via
   `Computability.codeS11` (`Computability.rice_semantic_decider_obstruction : ... -> Empty`)
   for any extensional property separating `codeConst cVal` from `codeDiverge`.
3. **Shape $L = \mathbb{N}$ ($\Pi^0_2$ Countable Totality) & $\Pi^0_1$ Co-Halting:**
   Kleene diagonal refutation of any computable enumeration of total $\mathbb{N} \to \mathbb{N}$
   programs (`Computability.totality_not_computably_enumerable : ... -> Empty`) and
   refutation of semidecidable co-halting (`Computability.coHalts_not_semidecidable_obstruction : ... -> Empty`).

> **Alignment Box 8.1 — Intuitionistic Diagonals Across Observation Shapes (@hct[8.2] / @hct[8.5] / @eff[EffectiveTopos.Computability.Halting]).**
>
> - **Classical Proof by Contradiction:** Appeals to `LEM` on $\exists k,\, T_1(e, x, k)$
>   and uses double-negation elimination to extract halting stages in Rice's theorem.
> - **Synthetic `endash` Formulation (`Computability.HigherHalting`, `0` axioms):**
>   Case-splitting only on the **decidable Boolean output** $b : \mathbf{2}$ actually
>   returned by a candidate total decider code (`b = false` vs. `b = true`) together
>   with `Computability.codeS11` self-specialization (`Computability.riceDiagCode`)
>   yields 100% choice-free, Markov-free proofs of Turing undecidability and Rice's
>   theorem.
> - **Non-Collapse Soundness Guards (`NC-28b` Parts 1 & 2):**
>   `Computability.computable_halting_decider_obstruction`,
>   `Computability.totality_not_computably_enumerable`, and
>   `Computability.coHalts_not_semidecidable_obstruction` all inhabit `... -> Empty`
>   with `axiomsUsed.size === 0`.

## 8.1 Shape $L = \mathbf{1}$: Intuitionistic Halting Undecidability and Rice's Theorem

Suppose `cDec : CodeVal` is a candidate total Boolean halting decider
(`Computability.TotalHaltingDeciderCode`). Forming the self-diagonal spoiler

$$
\mathsf{haltingSpoiler}(c_{\mathrm{dec}})
:= \mathsf{codeBranch}\bigl(\mathsf{codeConst}(0),\ \mathsf{codeDiverge}\bigr)
   \circ c_{\mathrm{dec}} \circ \mathsf{codeSelfPair}
$$

and evaluating $c_{\mathrm{dec}}$ on $\langle \mathrm{sp}, \mathrm{sp} \rangle$ produces
a concrete fuel $k$ and bit $b : \mathbf{2}$. If $b = \mathsf{false}$, $\mathrm{sp}(\mathrm{sp})$
halts in $k + 4$ steps (`Computability.haltingSpoiler_halts_when_false`), forcing
$b = \mathsf{true}$; if $b = \mathsf{true}$, output uniqueness forces every fuel budget
to branch into `codeDiverge` (`Computability.haltingSpoiler_diverges_when_true`),
eliminating `Halts` into `Empty` (`Computability.computable_halting_decider_obstruction`).

Replacing `codeSelfPair` by `Computability.codeSelfSpec` ($u \mapsto s^1_1(u, u)$ in $8$
ticks) upgrades the same argument to **Rice's Theorem**
(`Computability.rice_semantic_decider_obstruction`): for any semantic property $P$
invariant under `Computability.SameEvalBehavior` with $P(\mathsf{codeConst}(c))$ and
$\neg P(\mathsf{codeDiverge})$, the self-specialized program
$e^* := s^1_1(T, T)$ (`Computability.riceDiagCode`) has behavior identical to
$\mathsf{codeConst}(c)$ when $c_{\mathrm{Rice}}(e^*) = 0$ and identical to
$\mathsf{codeDiverge}$ when $c_{\mathrm{Rice}}(e^*) = 1$, refuting $c_{\mathrm{Rice}}$
without `LEM` or Markov's Principle!
<!-- evidence:VOL3-CH8-HALTING-AND-RICE -->

## 8.2 Shape $L = \mathbb{N}$: $\Pi^0_2$ Countable Totality and Co-Halting Separation

Observing termination simultaneously across the countable discrete diagram $L = \mathbb{N}$
defines `Computability.IsTotalNatProg`. Any candidate total enumerator $c_{\mathrm{enum}}$
of all total $\mathbb{N} \to \mathbb{N}$ programs is defeated constructively by

$$
\mathsf{diagPlusOne}(c_{\mathrm{enum}})
:= \mathsf{codeSucc} \circ \mathsf{codeEvalDyn} \circ \mathsf{codePair}(c_{\mathrm{enum}}, \mathsf{codeId}),
$$

which is itself total yet exceeds the $n$-th enumerated program by $+1$ at input $n$
(`Computability.totality_not_computably_enumerable`). Likewise, applying Russell's
constructive fixed-point negation $(Q \leftrightarrow \neg Q) \to \mathsf{Empty}$ to
$c_{\mathrm{co}} \circ \mathsf{codeSelfPair}$ proves that co-halting cannot be
semidecidable by any `CodeVal` (`Computability.coHalts_not_semidecidable_obstruction`).
<!-- evidence:VOL3-CH8-TOTALITY-AND-COHALTING -->

```en
import Computability.HigherHalting

namespace Vol3.Ch8

theorem halting_and_cohalting_both_obstructed :
    Prod
      (Computability.TotalHaltingDeciderCode -> Empty)
      (forall (cCo : Computability.CodeVal),
        (forall (e x : Computability.CodeVal),
          Computability.BiImp
              (Computability.Halts (Computability.haltsUnivSchedule cCo (Computability.CodeVal.pair e x)))
              (Computability.Halts (Computability.haltsUnivSchedule e x) -> Empty)) ->
        Empty) :=
  (Computability.computable_halting_decider_obstruction,
   Computability.coHalts_not_semidecidable_obstruction)

end Vol3.Ch8
```
