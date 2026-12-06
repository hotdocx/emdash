<a id="chapter-7"></a>

# Chapter 7. Higher `s`–`m`–`n` Staging, `W`-Type Search Trees, and Normal Forms

Once programs and data inhabit a single inductive-recursive tree universe
`Computability.CodeVal`, partial evaluation—specializing a two-argument program $e$ at a
fixed parameter $a$ to obtain a residual one-argument program $s^1_1(e, a)$—becomes a
purely algebraic tree operation (@hct[7.3], @hct[5.4], @eff[EffectiveTopos.Computability.Smn]).
Crucially, because `Computability.CodeVal` avoids unary Gödel blowup, `endash` admits a
**closed internal program** `Computability.codeS11` that computes $s^1_1(e, a)$ *inside*
`Computability.evalUniv` in $6$ ticks judgmentally by `rfl`!

> **Alignment Box 7.1 — Internal `s-1-1` Staging, Kleene Normal Form, & Diagram Profiles (@hct[7.3] / @hct[6.3] / @hct[7.1]).**
>
> - **Classical Table Patching:** Classical $s^m_n$ theorems patch Gödel-numbered
>   transition tables externally without providing an executable internal code of tiny
>   constant fuel.
> - **Synthetic `endash` Formulation (`Computability.HigherSmnNormalForm`, `0` axioms):**
>   `Computability.s11` specializes $e$ at $a$ with bidirectional universal equivalence
>   (`Computability.s11_forward`, `Computability.s11_backward`), and `Computability.codeS11`
>   internalizes $s^1_1$ inside `Computability.evalUniv` (`Computability.evalUniv_codeS11`
>   by `rfl`). Pairing `(fuel, out)` via Chapter 6's Cantor bijection yields Kleene's
>   primitive-recursive $T_1$ predicate `Computability.kleeneT` and output projection
>   `Computability.kleeneU` (`Computability.kleeneT_complete`, `Computability.kleeneT_sound`)
>   alongside `WType` search trees `Computability.boundedKleeneTree`.
> - **Non-Collapse Soundness Guard (`NC-28b` Part 3):** The family
>   `Computability.iterSuccCode` halts pointwise for every $n : \mathbb{N}$
>   (`Computability.iterSuccCode_halts_pointwise`), yet provably admits **no** uniform
>   finite fuel bound (`Computability.diagram_no_uniform_fuel_bound : ... -> Empty`).

## 7.1 Parametric $s^1_1$ Specialization and Closed Self-Code `codeS11`

Given $e, a : \mathsf{CodeVal}$, the residual program `Computability.s11` pairs the
quoted constant $\mathsf{codeConst}(a)$ with the runtime argument $\mathsf{codeId}$ and
pipes the resulting pair into $e$:

$$
s^1_1(e, a) := \mathsf{codeComp}\bigl(e,\ \mathsf{codePair}(\mathsf{codeConst}(a), \mathsf{codeId})\bigr).
$$

Forward correctness (`Computability.s11_forward`) lifts any $k$-step evaluation of $e$
on $\langle a, x \rangle$ to a $(k + 3)$-step evaluation of $s^1_1(e, a)$ on $x$, while
backward correctness (`Computability.s11_backward`) recovers the underlying evaluation of
$e$ on $\langle a, x \rangle$. Assembling AST constructor opcodes
`Computability.codeQuoteConst`, `Computability.codeMakePairProg`, and
`Computability.codeMakeComp` produces the closed internal code `Computability.codeS11`
satisfying

$$
\mathrm{evalUniv}\bigl(6,\ \mathsf{codeS11},\ \langle e, a \rangle\bigr) \equiv \mathrm{some}\bigl(s^1_1(e, a)\bigr)
$$

judgmentally by `rfl` (`Computability.evalUniv_codeS11`).
<!-- evidence:VOL3-CH7-SMN-AND-SELF-CODE -->

## 7.2 Kleene's $T_1$ Normal Form, `WType` Search, and Unbounded Time Profiles

Encoding a computation certificate $(k, v) \in \mathbb{N} \times \mathbb{N}$ as a single
natural number $t = \mathrm{pairNat}(k, v)$ defines Kleene's decidable predicate
`Computability.kleeneT` and result extractor `Computability.kleeneU`, verified by
completeness (`Computability.kleeneT_complete`) and soundness (`Computability.kleeneT_sound`)
and organized into bounded `WType` decision trees `Computability.boundedKleeneTree`
(@hct[6.3]). Finally, iterating composition $n$ times in `Computability.iterSuccCode`
exhibits a countable diagram of terminating computations whose step counts diverge
strictly past every uniform horizon $B : \mathbb{N}$
(`Computability.diagram_no_uniform_fuel_bound`, @hct[7.1]).
<!-- evidence:VOL3-CH7-KLEENE-NORMAL-FORM-AND-PROFILE -->

```en
import Computability.HigherSmnNormalForm

namespace Vol3.Ch7

def addOneFromPair : Computability.CodeVal :=
  Computability.codeComp Computability.codeSucc Computability.codeSnd

theorem internal_codeS11_executes_by_rfl :
    Computability.evalUniv 6 Computability.codeS11
      (Computability.CodeVal.pair addOneFromPair (Computability.CodeVal.atom 99))
    = Option.some (Computability.s11 addOneFromPair (Computability.CodeVal.atom 99)) := rfl

theorem pointwise_terminating_yet_unbounded :
    Prod
      (forall (n : Nat),
        Computability.evalUniv (Nat.succ n) (Computability.iterSuccCode n) (Computability.CodeVal.atom 0)
          = Option.some (Computability.CodeVal.atom n))
      ((Sigma (B : Nat), forall (n : Nat), Sigma (v : Computability.CodeVal),
          Computability.evalUniv B (Computability.iterSuccCode n) (Computability.CodeVal.atom 0) = Option.some v)
        -> Empty) :=
  (Computability.iterSuccCode_halts_pointwise, Computability.diagram_no_uniform_fuel_bound)

end Vol3.Ch7
```
