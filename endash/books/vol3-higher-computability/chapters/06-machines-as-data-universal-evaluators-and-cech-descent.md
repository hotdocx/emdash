<a id="chapter-6"></a>

# Chapter 6. Machines as Data, Universal Evaluators, and Čech Coding Descent

In classical recursion theory, programs are encoded into unary natural numbers via
quadratic Gödel pairing $\langle x, y \rangle = \binom{x + y + 1}{2} + x$. While
bijective on $\mathbb{N} \times \mathbb{N}$, iterating quadratic pairing across nested
syntactic combinators explodes exponentially in unary Peano representation—turning a
three-node composition into millions of successor constructors and forcing proof
assistants to mark compiled indices `noncomputable`.

In `Computability.UniversalMachine`, we establish **both** pillars cleanly with `0`
axioms:

1. **Constructive Cantor Pairing (`Computability.cantorPairEquiv`):** A pure additive
   anti-diagonal equivalence $(\mathbb{N} \times \mathbb{N}) \simeq \mathbb{N}$
   (`Computability.pairNat`, `Computability.unpairNat`, `Computability.unpair_pair`,
   `Computability.pair_unpair`) for trace indexing and countable diagonalization.
2. **First-Class `WType` Program-and-Data Trees (`Computability.CodeVal`):** Using
   kernel Martin-Löf $W$-types from @vol0[chapter-5], `Computability.CodeVal` represents
   atoms, pairs, quoted constants, compositions, conditionals, and dynamic evaluation
   nodes directly as well-founded trees whose projections and universal dispatch execute
   in $O(1)$ judgmental `rfl` steps (@hct[6.2], @hct[4.9], @eff[EffectiveTopos.Computability.Universal]).

> **Alignment Box 6.1 — First-Class `WType` Universal Machines & Čech Descent (@hct[6.2] / @hct[4.9] / @eff[EffectiveTopos.Computability.Universal]).**
>
> - **Classical Arithmetization:** Turing tables are serialized into unary Gödel integers
>   whose decoding loops preclude fast definitional evaluation inside type theory.
> - **Synthetic `endash` Formulation (`Computability.UniversalMachine`, `0` axioms):**
>   `Computability.CodeVal := WType (Sum Nat Nat) codeTagArity` unifies programs and
>   data with $O(1)$ pairing `Computability.CodeVal.pair` and projections
>   `Computability.codeVal_fst_pair` / `Computability.codeVal_snd_pair`. The universal
>   interpreter `Computability.evalUniv` satisfies self-interpretation
>   `Computability.evalUniv_codeEvalDyn` **by `rfl`**, fuel monotonicity
>   (`Computability.evalUniv_mono`), output uniqueness (`Computability.evalUniv_unique`),
>   and Rosolini partiality lifting `Computability.evalPart`.
> - **Coding Convention Invariance & `cas_trace`:** `Computability.cechCodingDescent`
>   and `Computability.swapPairCode_involutive` establish representation independence
>   across factored codings, while `Computability.universalPlusTwo_cert` certifies
>   universal runs via `by cas_trace`.

## 6.1 Constructive Anti-Diagonal Pairing $(\mathbb{N} \times \mathbb{N}) \simeq \mathbb{N}$

Advancing along anti-diagonal shells $s = x + y$ via `Computability.diagNext` and
triangular offsets $\Delta(s) = \sum_{j=0}^s j$ (`Computability.triSum`), we define

$$
\mathrm{pairNat}(x, y) := \Delta(x + y) + x,
\qquad
\mathrm{unpairNat}(n) := \mathrm{diagNext}^n(0, 0).
$$

Walking $x$ steps down shell $x + y$ (`Computability.walkAntiDiag`) proves both roundtrip
identities `Computability.pair_unpair` and `Computability.unpair_pair` without division
or classical arithmetic, assembling `Computability.cantorPairEquiv`.
<!-- evidence:VOL3-CH6-CANTOR-PAIRING-EQUIV -->

## 6.2 `WType` Program-and-Data Trees, Self-Interpretation, and Čech Descent

An element of `Computability.CodeVal` is either an atomic payload
$\mathrm{atom}(n)$ (`inl n`, arity $\mathsf{Empty}$) or an instruction/data node
(`inr op`) covering pairs, `Computability.codeConst`, `Computability.codeComp`,
`Computability.codePair`, `Computability.codeBranch`, `Computability.codeId`,
`Computability.codeSucc`, `Computability.codeFst`, `Computability.codeSnd`,
`Computability.codeQuoteConst`, `Computability.codeEvalDyn`, AST constructors
`Computability.codeMakeComp` / `Computability.codeMakePairProg`, and
`Computability.codeDiverge`. Because `WType.rec` reduces in one head step on
`WType.sup`, self-interpretation holds definitionally:

$$
\mathrm{evalUniv}(m + 1,\ \mathsf{codeEvalDyn},\ \langle e, x \rangle) \equiv \mathrm{evalUniv}(m, e, x).
$$

Monotonicity (`Computability.evalUniv_mono`) and deterministic uniqueness
(`Computability.evalUniv_unique`) lift `Computability.evalUniv` into the Rosolini monad
as `Computability.evalPart`, while `Computability.cechCodingDescent` captures Čech
semantic descent across overlapping coding conventions.
<!-- evidence:VOL3-CH6-UNIVERSAL-EVALUATOR-AND-DESCENT -->

```en
import Computability.UniversalMachine

namespace Vol3.Ch6

theorem cantor_roundtrip_sample :
    Computability.unpairNat (Computability.pairNat (3, 4)) = (3, 4) := rfl

theorem universal_self_eval_plus_two :
    Computability.evalUniv 4 Computability.codeEvalDyn
      (Computability.CodeVal.pair Computability.codePlusTwo (Computability.CodeVal.atom 5))
    = Option.some (Computability.CodeVal.atom 7) := rfl

end Vol3.Ch6
```
