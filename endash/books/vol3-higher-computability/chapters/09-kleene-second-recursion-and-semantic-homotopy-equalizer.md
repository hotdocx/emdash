<a id="chapter-9"></a>

# Chapter 9. Kleene's Second Recursion Theorem, Quines, and the Semantic Homotopy Equalizer

Can a finite program contain its own description? At the **intensional syntactic**
level, well-founded inductive trees forbid strict self-containment: wrapping any tree
$v : \mathsf{CodeVal}$ inside a constructor strictly increases tree depth, so
$(v = \mathsf{codeConst}(v)) \to \mathsf{Empty}$ (@hct[9.2]). Kleene's insight is that
self-reference lives instead in the **semantic evaluation equalizer**: using $s^1_1$
self-specialization together with universal interpretation, every total computable code
transformer $f$ admits an explicit program $e^*_f$ whose partial evaluation behavior
agrees with $f(e^*_f)$ (@hct[9.4], @eff[EffectiveTopos.Computability.RecursionTheorem]).

In `Computability.SecondRecursion`, univalence (`ua`) and function extensionality (`ext`)
from @vol0[chapter-26] promote Kleene's equivalence into an **identity path** inside the
semantic graph space `CodeVal -> Type` (@hct[9.3]), allowing arbitrary search-solution
families to transport coherently across recursive fixed points (@hct[9.1]) while
producing a live executable **Quine** `Computability.quineCode`.

> **Alignment Box 9.1 — Syntactic Anti-Fixpoint vs. Univalent Semantic Equalizer (@hct[9.2] / @hct[9.3] / @hct[9.4] / @hct[9.1]).**
>
> - **Classical Index Formulation:** Kleene's recursion theorem states an external
>   metatheorem $\exists e^*,\, \varphi_{e^*} \simeq \varphi_{f(e^*)}$ without turning
>   partial equivalence into a first-class identity path.
> - **Synthetic `endash` Formulation (`Computability.SecondRecursion`, `0` axioms):**
>   `Computability.kleeneFixedPoint` constructs $e^*(c_F) := s^1_1(T_{c_F}, T_{c_F})$
>   with bidirectional step-indexed correctness (`Computability.kleene_srt_forward`,
>   `Computability.kleene_srt_backward`). Applying `ua` and `ext` yields
>   `Computability.kleene_semantic_equalizer_path`, inhabiting
>   `Computability.SemanticHaltsEqualizer` (`Computability.kleene_semantic_equalizer_witness`)
>   and transporting solution families via `Computability.kleene_sol_transport`.
> - **Non-Collapse Soundness Guard (`NC-29a` Part 1) & Live Quine:**
>   Intensional syntax refutes `v = codeConst v` (`Computability.syntactic_const_no_fixpoint : ... -> Empty`),
>   whereas `Computability.quineCode := kleeneFixedPoint codeQuoteConst` evaluates on
>   $\mathrm{atom}(0)$ to $\mathrm{some}(\mathsf{quineCode})$ (`Computability.quine_outputs_self`
>   and `Computability.quine_trace_cert` via `by cas_trace`).

## 9.1 Intensional `WType` Anti-Fixpoint vs. Kleene Self-Specialization

Measuring outer literal-quote wrappers via `Computability.constDepth` gives
$\mathrm{constDepth}(\mathsf{codeConst}(v)) \equiv \mathrm{constDepth}(v) + 1$, from
which `Nat.ne_succ_self` refutes $\Sigma_{v : \mathsf{CodeVal}} (v = \mathsf{codeConst}(v))$
(`Computability.syntactic_const_no_fixpoint`).

To construct semantic fixed points for any transformer code $c_F : \mathsf{CodeVal}$, we
define the template `Computability.kleeneTemplate` and fixed point `Computability.kleeneFixedPoint`:

$$
T(c_F) := \mathsf{codeEvalDyn} \circ \mathsf{codePair}\bigl(c_F \circ \mathsf{codeSelfSpec},\ \mathsf{codeSnd}\bigr),
\qquad
e^*(c_F) := s^1_1\bigl(T(c_F),\, T(c_F)\bigr).
$$

Whenever $c_F$ halts on $e^*(c_F)$ returning $f^*$, forward (`Computability.kleene_srt_forward`)
and backward (`Computability.kleene_srt_backward`) staging establish pointwise halting
equivalence `Computability.kleene_halts_equiv`. Specializing $c_F := \mathsf{codeQuoteConst}$
yields the self-reproducing quine `Computability.quineCode` satisfying

$$
\mathrm{evalUniv}\bigl(17,\ \mathsf{quineCode},\ \mathrm{atom}(0)\bigr) = \mathrm{some}(\mathsf{quineCode}).
$$
<!-- evidence:VOL3-CH9-KLEENE-SRT-AND-QUINE -->

## 9.2 The Univalent Semantic Homotopy Equalizer

For each program $p : \mathsf{CodeVal}$ and input $x : \mathsf{CodeVal}$, let
$\mathsf{SemHaltsDomain}(p, x) : \mathsf{Grpd}(0)$ be its Rosolini halting proposition
(`Computability.SemHaltsDomain`). Applying `ua` to `Computability.kleene_halts_equiv`
at each input $x$ produces the univalent family of paths
`Computability.kleene_semantic_equalizer_path`:

$$
\prod_{x : \mathsf{CodeVal}} \Bigl(\mathsf{SemHaltsDomain}\bigl(e^*(c_F), x\bigr) =_{\mathsf{Grpd}(0)} \mathsf{SemHaltsDomain}(f^*, x)\Bigr),
$$

inhabiting `Computability.SemanticHaltsEqualizer` and transporting halting witnesses
judgmentally via `coe` in `Computability.kleene_sol_transport`.
<!-- evidence:VOL3-CH9-SEMANTIC-EQUALIZER-UA -->

```en
import Computability.SecondRecursion

namespace Vol3.Ch9

theorem intensional_vs_semantic_self_reference :
    Prod
      ((Sigma (v : Computability.CodeVal), v = Computability.codeConst v) -> Empty)
      (Computability.evalUniv 17 Computability.quineCode (Computability.CodeVal.atom 0)
        = Option.some Computability.quineCode) :=
  (Computability.syntactic_const_no_fixpoint, Computability.quine_outputs_self)

end Vol3.Ch9
```
