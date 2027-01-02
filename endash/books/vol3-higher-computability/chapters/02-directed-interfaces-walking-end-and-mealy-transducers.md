<a id="chapter-2"></a>

# Chapter 2. Directed Interfaces, `WalkingEnd`, and Oriented Mealy $\omega$-Transducers

Before introducing unbounded memory tapes or syntax encodings, computation begins with
**causal state-transition interfaces**: machines that consume one input token at each
directed clock tick, update an internal state, and emit an immediate output token
(@hct[2.1]). In classical automata theory, Mealy machines are presented as set-level
transition tables whose sequential composition is verified by ad hoc tuple reassociation.
In Functorial Type Theory (@vol0[chapter-10]), causal iteration is governed instead by
the **directed unary clock** `WalkingEnd`—the free category on a single object
`WalkingEnd.base` and a non-invertible endomorphism `WalkingEnd.loop`.

> **Alignment Box 2.1 — Directed Mealy Transducers & Clock Irreversibility (@hct[2.1] / @hct[1.6] / @hct[1.8]).**
>
> - **Classical Automata Presentation:** Mealy machines $(S, I, O, \delta, \lambda)$
>   treat time steps as external indices $t \in \mathbb{N}$ without categorical variance.
> - **Synthetic `endash` Formulation (`Computability.MealyTransducers`, `0` axioms):**
>   `Computability.Mealy` packages causal transition maps $S \to I \to S \times O$ with
>   associative sequential pipelines `Computability.Mealy.seqComp`, parallel tensoring
>   `Computability.Mealy.parComp`, and list-stream semantics `Computability.runStream`.
>   Autonomous execution along `WalkingEnd` (`Computability.runAutonomousClock`) separates
>   directed computation from reversible groupoid monodromy on `Circle`, while stateless
>   carriers recover lax 2-categorical families `Computability.statelessClockLaxFamily`
>   via bunched `fun^f (x : WalkingEnd; y : WalkingEnd)`.
> - **Non-Collapse Soundness Guard (`NC-28a` Part 1):** `Computability.mealy_clock_irreversible`
>   refutes `IsIso WalkingEnd WalkingEnd.base WalkingEnd.base WalkingEnd.loop -> Empty`.

## 2.1 Oriented Mealy Machines and Functorial Stream Pipelines

For state space $S : \mathsf{Grpd}(0)$, input alphabet $I : \mathsf{Grpd}(0)$, and output
alphabet $O : \mathsf{Grpd}(0)$, an **oriented Mealy transducer**
$M : \mathsf{Mealy}(S, I, O)$ (`Computability.Mealy`) is given by a single step map

$$
\mathrm{step}_M : S \longrightarrow I \longrightarrow S \times O.
$$

Given $M_1 : \mathsf{Mealy}(S_1, A, B)$ and $M_2 : \mathsf{Mealy}(S_2, B, C)$, their
**sequential composition** $M_1 \ggg M_2 : \mathsf{Mealy}(S_1 \times S_2, A, C)$
(`Computability.Mealy.seqComp`) feeds the immediate output of $M_1$ into $M_2$ within
the same clock tick:

$$
\mathrm{step}_{M_1 \ggg M_2}\bigl((s_1, s_2), a\bigr)
:= \bigl((s_1', s_2'), c\bigr),
\quad
(s_1', b) = \mathrm{step}_{M_1}(s_1, a),
\quad
(s_2', c) = \mathrm{step}_{M_2}(s_2, b).
$$

Iterating $\mathrm{step}_M$ along a finite input word $xs : \mathsf{List}(I)$ yields
$\mathrm{runStream}(M, xs) : S \to S \times \mathsf{List}(O)$ (`Computability.runStream`).
By structural induction on $xs$, `Computability.seqComp_runStream_out`,
`Computability.seqComp_id_left_out`, `Computability.seqComp_id_right_out`, and
`Computability.seqComp_assoc_out` establish exact functoriality and 3-stage output
associativity:

$$
\pi_2\bigl(\mathrm{runStream}(M_1 \ggg M_2, xs)(s_1, s_2)\bigr)
= \pi_2\Bigl(\mathrm{runStream}\bigl(M_2,\, \pi_2(\mathrm{runStream}(M_1, xs)(s_1))\bigr)(s_2)\Bigr).
$$
<!-- evidence:VOL3-CH2-MEALY-STREAM-FUNCTORIALITY -->

## 2.2 `WalkingEnd` Clock Irreversibility vs. Stateless Lax Recovery

When the input alphabet is specialized to the terminal trigger $\mathbf{1}$, an
autonomous transition $f : S \to S$ defines an action of the directed clock category
`WalkingEnd` via Došen spine encoding $\mathrm{Hom}_{\mathsf{WalkingEnd}}(\star, \star) \simeq \mathbb{N}$
(`Computability.runAutonomousClock`). Crucially, unlike the fundamental groupoid
$\Pi_1(S^1)$ where `Circle.loop` is an isomorphism, the directed clock generator
`WalkingEnd.loop` is strictly irreversible (`Computability.mealy_clock_irreversible`,
@hct[1.6]). Conversely, collapsing the state space to a stateless carrier recovers
ordered lax transformation action across `;` (`Computability.statelessClockLaxFamily`,
@hct[1.8]), while stateful bitstream transducers such as `Computability.parityTransducer`
admit LCF-certified execution proofs via `by cas_trace` (`Computability.parityStream_cert`).
The clock is a weak map from the walking endomorphism to spaces.
Its object is the natural numbers and its generating arrow is
successor. Its composition comparison gives the two-tick equation
at zero. Congruence of iteration proves the same statement at
every initial state. The computation in the stateless strict
family below still holds by reflexivity.

<!-- evidence:VOL3-CH2-WALKING-END-AND-CAS-PARITY -->

```en
import Computability.MealyTransducers
import Computability.LaxClockTransducers

namespace Vol3.Ch2

theorem parity_four_bits_exact :
    (Computability.runStream Computability.parityTransducer [true, true, false, true] false).snd
      = [true, false, false, true] := rfl

theorem double_tick_autonomous :
    Computability.runAutonomousClock Nat.succ (WalkingEnd.loop ∘ WalkingEnd.loop) 10 = 12 :=
  Computability.runAutonomousClock_double_loop Nat.succ 10

theorem directed_clock_not_iso :
    IsIso WalkingEnd WalkingEnd.base WalkingEnd.base WalkingEnd.loop -> Empty :=
  Computability.mealy_clock_irreversible

theorem stateless_family_strict_on_double_loop :
    (Computability.statelessClockLaxFamilyTyped.map0 WalkingEnd.base).map1
      (compCat WalkingEnd WalkingEnd.loop WalkingEnd.loop) =
    compCat (CatCart 0)
      ((Computability.statelessClockLaxFamilyTyped.map0 WalkingEnd.base).map1 WalkingEnd.loop)
      ((Computability.statelessClockLaxFamilyTyped.map0 WalkingEnd.base).map1 WalkingEnd.loop) :=
  Computability.statelessClockLaxFamily_strict_on_double_loop

theorem clock_divider_seven_ticks_exact :
    Computability.runPhaseDiv2Ticks 7 false = 3 := rfl

theorem clock_divider_not_strict :
    Nat.add
      (HigherCategory.laxMap1 Computability.WalkingEndStrict2Cat Computability.NatLePoset2Cat
        Computability.clockDiv2LaxFunctor tt tt WalkingEnd.loop)
      (HigherCategory.laxMap1 Computability.WalkingEndStrict2Cat Computability.NatLePoset2Cat
        Computability.clockDiv2LaxFunctor tt tt WalkingEnd.loop) =
    HigherCategory.laxMap1 Computability.WalkingEndStrict2Cat Computability.NatLePoset2Cat
      Computability.clockDiv2LaxFunctor tt tt (compCat WalkingEnd WalkingEnd.loop WalkingEnd.loop) ->
    Empty :=
  Computability.clockDiv2_refutes_strict

end Vol3.Ch2
```

## 2.3 `FunCatLax` Families vs. Genuinely Non-Strict $2\times$ Clock-Divider Lax Functors

A foundational distinction separates **strict functors living inside a lax functor
$\omega$-category** from **genuinely non-strict lax functors** (@vol0[chapter-28]):

- **Strict objects of `FunCatLax` (`FunctorLax`).**
  In `Computability.statelessClockLaxFamily : FunCatLax WalkingEnd (FunCatLax WalkingEnd (CatLax 0))`,
  `FunCatLax A B` denotes the Gray/lax functor $\omega$-category $[A, B]_{\mathrm{lax}}$ whose
  *morphisms* are lax transformations, whereas every *object* $F : \mathsf{FunCatLax}(A, B)$
  is still a strict $\omega$-functor preserving `WalkingEnd.loop ∘ WalkingEnd.loop`
  judgmentally by `rfl` (`Computability.statelessClockLaxFamily_strict_on_double_loop`).
- **Genuinely non-strict $2\times$ clock division (`Computability.LaxClockTransducers`).**
  A hardware or stream **clock divider** that emits one downstream tick for every two
  upstream ticks maps $n$ ticks of `WalkingEnd` to $\lfloor n / 2 \rfloor$ in the poset
  2-category $(\mathbb{N}, +, 0, \le)$ (`Computability.NatLePoset2Cat`). Because
  $\lfloor 0 / 2 \rfloor = 0$, it preserves the identity clock strictly (`rfl`,
  `Computability.clockDiv2_normal_on_id`), yet on `WalkingEnd.loop ∘ WalkingEnd.loop`
  we have $\lfloor 1/2 \rfloor + \lfloor 1/2 \rfloor = 0 < 1 = \lfloor 2/2 \rfloor$.
  Superadditivity $\lfloor m/2 \rfloor + \lfloor k/2 \rfloor \le \lfloor (m+k)/2 \rfloor$
  (`Computability.clockDiv2_superadditive`) packages `Computability.clockDiv2NormalLaxFunctor`
  as a genuinely non-strict `HigherCategory.NormalLaxFunctor2` that refutes strict
  functoriality (`Computability.clockDiv2_refutes_strict`) and refutes pseudo-functor
  invertibility (`Computability.clockDiv2_not_pseudo`), while agreeing at every tick budget
  $n$ with the stateful `Bool`-phase Mealy divider `Computability.phaseDiv2Mealy`
  (`Computability.runPhaseDiv2Ticks_eq_clockDiv2`) and represented in the library by
  `HigherCategory.ClockDiv2Native : NormalSkew.Normal DiscreteNatAddCat OrderedNatAddCat`.
  The unit computes by `HigherCategory.clockDiv2Native_unitor_rfl`.
  For two ticks the compositor goes from zero to one. A recursive
  inverse witness would give a return arrow, which is impossible
  by `HigherCategory.clockDiv2Native_compositor_non_omegaEquiv`.
<!-- evidence:VOL3-CH2-NONSTRICT-CLOCK-DIVIDER-LAX-FUNCTOR -->
