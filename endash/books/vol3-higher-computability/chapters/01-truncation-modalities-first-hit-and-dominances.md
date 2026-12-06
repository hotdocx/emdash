<a id="chapter-1"></a>

# Chapter 1. Truncation Modalities, First-Hit Search, and Homotopical Dominances

Classical recursion theory treats partiality as an external meta-operation: a partial
function $f : X \rightharpoonup Y$ is presented as a subset of $X \times Y$ whose
domain may fail to be decidable, and extracting a halting stage from existential
termination appeals tacitly to classical logic. When the codomain $Y$ is promoted from
a discrete set to an untruncated homotopy type $Y : \mathsf{Grpd}(0)$—whose points may
carry non-trivial loops and higher coherences—any naive attempt to eliminate a
propositional halting witness directly into $Y$ is blocked by the truncation barrier of
@vol0[chapter-7].

In `endash` (`v2.1.0`), `Computability.Dominance` resolves this tension with `0` axioms
inside our constructive, choice-free metatheory. By combining native `Nat`-indexed
$(d - 1)$-truncation (`PropTrunc A := Trunc 0 A`) with the Kraus–Escardó bounded
first-hit operator `Computability.muUpTo`, we prove that propositional halting support
`Computability.Halts` is univalently equivalent to the canonical minimal-stage type
`Computability.CanonicalHit`, allowing partial computations to take values in arbitrary
untruncated $\infty$-groupoids (@hct[1.2], @hct[3.4], @eff[EffectiveTopos.Dominance.Rosolini]).

> **Alignment Box 1.1 — Rosolini Dominances & Constructive Witness Extraction (@hct[1.2] / @hct[3.4] / @eff[EffectiveTopos.Dominance.Rosolini]).**
>
> - **Classical Set-Theoretic Picture:** Partial recursive maps $f : \mathbb{N} \rightharpoonup \mathbb{N}$
>   use adjoined undefinedness tokens $\bot$, and minimization $\mu k.\, P(k) = 1$
>   relies on classical well-ordering of $\mathbb{N}$.
> - **Synthetic `endash` Formulation (`Computability.Dominance`, `0` axioms):**
>   A semidecidable schedule is a Boolean stream $P : \mathbb{N} \to \mathbf{2}$
>   (`Computability.SemidecProp`), and halting is the $(-1)$-truncation
>   $\mathsf{Halts}(P) := \lVert \Sigma (n : \mathbb{N}),\, P(n) = \mathsf{true} \rVert_{-1}$.
>   Because `Computability.CanonicalHit` is proved to be an $h$-proposition
>   (`Computability.canonicalHit_isProp`), `PropTrunc.rec` extracts the exact earliest
>   halting stage without Markov's Principle or excluded middle.
> - **Non-Collapse Soundness Guard:** The silent schedule `Computability.neverSchedule`
>   is refuted (`Computability.halts_never_elim : Halts neverSchedule -> Empty`), while
>   `Computability.halts_now` inhabits `Halts nowSchedule` at stage $0$.

## 1.1 Semidecidable Schedules and Propositional Halting Support

A **Rosolini semidecidable schedule** (`Computability.SemidecProp`) is a step-indexed
probe $P : \mathbb{N} \to \mathbf{2}$ testing whether an observation has succeeded at
clock stage $n$. Its raw witness space and propositional halting support are

$$
\mathsf{RawHit}(P) := \sum_{n : \mathbb{N}} \bigl(P(n) = \mathsf{true}\bigr),
\qquad
\mathsf{Halts}(P) := \bigl\lVert \mathsf{RawHit}(P) \bigr\rVert_{-1}.
$$

Because $\mathbf{2} = \mathsf{Bool}$ is proved to be an $h$-set via constructive
Hedberg path normalization (`Computability.bool_isSet`), each fiber $P(n) = \mathsf{true}$
is an $h$-proposition, while $\mathsf{RawHit}(P)$ itself may admit infinitely many
distinct stage witnesses whenever $P$ fires repeatedly. Applying kernel $(-1)$-truncation
collapses those redundant timestamps into a single $h$-proposition `Computability.Halts`
(`Computability.halts_isProp`).

## 1.2 The Kraus–Escardó Bounded First-Hit Operator $\mu_{\le n}$

To recover a canonical stage from `Computability.Halts` without appealing to classical
choice or linear-order trichotomy, `Computability.muUpTo` scans $0, 1, \dots, n$ and
locks onto the first firing stage:

$$
\mu_{\le 0}(P) := 0,
\qquad
\mu_{\le m+1}(P) :=
\begin{cases}
  \mu_{\le m}(P) & \text{if } P(\mu_{\le m}(P)) = \mathsf{true}, \\
  m + 1 & \text{if } P(\mu_{\le m}(P)) = \mathsf{false}.
\end{cases}
$$

Two elementary algebraic properties govern $\mu_{\le n}(P)$:

1. **Hit Preservation (`Computability.muUpTo_hits_of_hit`):** Whenever $P(n) = \mathsf{true}$,
   $P(\mu_{\le n}(P)) = \mathsf{true}$.
2. **Additive Locking (`Computability.muUpTo_add_locked`):** Once $P(\mu_{\le n}(P)) = \mathsf{true}$,
   every later budget $n + d$ satisfies $\mu_{\le n + d}(P) = \mu_{\le n}(P)$.

Combining additive locking at $(n_1, n_2)$ and $(n_2, n_1)$ with commutativity
$n_1 + n_2 = n_2 + n_1$ yields **Kraus–Escardó constancy**
(`Computability.muUpTo_const_on_hits`): for *any* two stages $n_1, n_2$ at which $P$
fires,

$$
\mu_{\le n_1}(P) = \mu_{\le n_1 + n_2}(P) = \mu_{\le n_2 + n_1}(P) = \mu_{\le n_2}(P).
$$

Consequently, the fixed-point witness space

$$
\mathsf{CanonicalHit}(P) := \sum_{k : \mathbb{N}} \bigl(P(k) = \mathsf{true}\bigr) \times \bigl(\mu_{\le k}(P) = k\bigr)
$$

is an $h$-proposition (`Computability.canonicalHit_isProp`), and `PropTrunc.rec`
produces the `0`-axiom equivalence $\mathsf{CanonicalHit}(P) \simeq \mathsf{Halts}(P)$
(`Computability.canonicalHit_equiv_halts`).
<!-- evidence:VOL3-CH1-KRAUS-ESCARDO-FIRST-HIT -->

## 1.3 Homotopical Dominances and the Untruncated Partiality Monad

Following @hct[3.4], a **homotopical dominance** (`Computability.HomotopicalDominance`)
on `Grpd(0)` specifies a class of domain types $\mathcal{D} : \mathsf{Grpd}(0) \to \mathsf{Grpd}(1)$
containing $\mathbf{1}$ (total definedness) and closed under dependent sums
$\Sigma_{a : A} B(a)$ (sequential composition of definedness obligations). Its
associated partial-map classifier is $L_{\mathcal{D}}(Y) := \Sigma_{A : \mathsf{Grpd}(0)} \mathcal{D}(A) \times (A \to Y)$.

Specializing to Rosolini schedules yields the constructive partiality monad
`Computability.Part`:

$$
\mathsf{Part}(A) := \sum_{P : \mathsf{SemidecProp}} \bigl(\mathsf{Halts}(P) \longrightarrow A\bigr)
$$

for **arbitrary** untruncated $A : \mathsf{Grpd}(0)$, equipped with total unit
`Computability.Part.ret`, divergence `Computability.Part.bot`, functorial action
`Computability.Part.map`, and sequential Kleisli composition `Computability.Part.bind`.
<!-- evidence:VOL3-CH1-ROSOLINI-PARTIALITY-MONAD -->

```en
import Computability.Dominance

namespace Vol3.Ch1

def hitsAtThree (n : Nat) : Bool :=
  Bool.or (Nat.beq n 3) (Nat.beq n 7)

theorem canonical_stage_locks_at_three :
    Computability.muUpTo hitsAtThree 7 = 3 := rfl

theorem part_bind_evaluates_cleanly :
    (Computability.Part.ret 42).snd Computability.halts_now = 42 := rfl

theorem silent_schedule_never_halts (h : Computability.Halts Computability.neverSchedule) :
    Empty :=
  Computability.halts_never_elim h

end Vol3.Ch1
```
