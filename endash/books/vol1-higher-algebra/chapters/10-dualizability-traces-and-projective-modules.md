<a id="chapter-10"></a>

# Chapter 10. Dualizable Objects, Symmetric Monoidal & Dennis Traces, and Projective Modules

In a symmetric monoidal category $(\mathcal{M}, \otimes, \mathbb{I}, \beta)$
([Chapter 7](#chapter-7), @vol0[chapter-11]), asking when an object $X$ behaves
like a "finite-dimensional vector space" without mentioning bases or coordinates
leads directly to **monoidal dualizability** (@ha[4.6.1.7] / @kerodon[01C2] /
@stacks[0FFP]), **symmetric monoidal traces** $\mathrm{tr}(f) \in \mathrm{End}_{\mathcal{M}}(\mathbb{I})$,
the **Dennis / Hattori–Stallings trace** into $HH_0(A) = A/[A, A]$
([Loday 1998](#ref-loday)), and the classical theorem identifying **dualizable
$R$-modules** with **finitely generated projective $R$-modules** (@ha[7.2.2.7] /
@kerodon[01CJ] / @stacks[0593], building on Volume 0's Karoubi retracts in
@vol0[chapter-14]).

This chapter informalizes `HigherAlgebra.DualizabilityTrace` (`0` axioms,
`0 LOC` TCB delta).

> **Alignment Box 10.1 — Multi-Source Synthesis: Monoidal Dualizability, Trace Cyclicity, & Projective Modules (@ha[4.6.1.7], @ha[7.2.2.7] / @kerodon[01C2] / @kerodon[01CJ] / @stacks[0FFP] / @stacks[0593] / @mathlib[CategoryTheory.Monoidal.Rigid.Basic]).**
>
> - **Classical Operadic & Ring-Theoretic Approach (*Higher Algebra* §4.6.1 & §7.2.2, [Stacks](#ref-stacks) `0FFP` & `0593`):**
>   In $\mathcal{M}^\otimes \to \mathrm{Fin}_*$, an object $X$ is dualizable iff
>   its homotopy-category image in $h\mathcal{M}$ admits a right/left dual $X^\vee$
>   with coevaluation $\mathrm{coev} : \mathbb{I} \to X \otimes X^\vee$ and
>   evaluation $\mathrm{ev} : X^\vee \otimes X \to \mathbb{I}$ satisfying both
>   zig-zag triangle identities. In $\mathrm{Mod}_R^\heartsuit$, dualizable
>   objects are retracts of finite free modules $R^n$—frequently proved in
>   classical libraries using non-constructive `Finset` sums and choice of
>   generators.
> - **Constructive Synthetic Realization in `endash` (`HigherAlgebra.DualizabilityTrace`, `0` axioms):**
>   1. `DualityDatum1 M X` packages `(dualObj, coev, ev, snakeLeft, snakeRight)`
>      in any `MonoidalCat1` with explicit associators and unitors, while
>      `symmBidualCoev` and `symmBidualEv` twist along the braiding $\beta_{X, X^\vee}$
>      and `symMonTrace_cyclic` proves **general categorical trace cyclicity**
>      $\mathrm{tr}(g \circ f) = \mathrm{tr}(f \circ g)$ for arbitrary dual-mate
>      compatible morphisms $f : X \to Y$ and $g : Y \to X$;
>   2. `HH0Set A` constructs $HH_0(A) = A/[A, A]$ synthetically via HoTT
>      `Pushout` + `Trunc0` (@vol0[chapter-30], `0` setoids!), proving
>      `hh0_cyclic : [a * b] = [b * a]`, `dennisTraceMat2F2_cyclic`, and Morita
>      non-vanishing `mat2_hh0_E11_ne_zero : [E_{11}] ≠ [0]` on $M_2(\mathbb{F}_2)$;
>   3. `FreePowRMod R n` ($R^{\oplus n}$ by structural recursion on $n : \mathbb{N}$)
>      gives **constructive two-way conversions** `dualizableRMod_implies_fgProjective`
>      and `fgProjective_implies_dualizableRMod` between finite dual bases
>      $(x_i \in P,\; \xi_i \in \mathrm{Hom}_R(P, R))_{i < n}$ and Karoubi
>      retracts $(n,\; s : P \to R^n,\; r : R^n \to P,\; r \circ s = \mathrm{id}_P)$!
> - **Anti-Collapse Soundness Guard (`NC-16b` Part 1):**
>   The finitely generated torsion $\mathbb{Z}$-module $\mathbb{Z}/2\mathbb{Z}$
>   satisfies $\mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}) = 0$
>   (`z2_to_int_linear_is_zero`) because $f(1) + f(1) = f(1 + 1) = f(0) = 0$
>   forces $f(1) = 0$ in torsion-free $\mathbb{Z}$, and is therefore proved
>   **not dualizable over $\mathbb{Z}$ for *every* candidate dual carrier $D$**
>   (`z2_not_dualizable_over_Z`), refuting any conflation of "finitely presented"
>   with "dualizable"!

## 10.1 Zig-Zag Snake Identities and Symmetric Biduality

Let $M$ be a monoidal category (`CategoryTheory.MonoidalCat1`) with unit
$\mathbb{I}$, tensor $\otimes$, associator $\alpha_{X,Y,Z}$, and unitors
$\lambda_X, \rho_X$. A **duality datum** (`DualityDatum1 M X`, @ha[4.6.1.7] /
@kerodon[01C2] / @stacks[0FFP]) equips $X$ with a dual object $X^\vee$,
$\mathrm{coev} : \mathbb{I} \to X \otimes X^\vee$, and
$\mathrm{ev} : X^\vee \otimes X \to \mathbb{I}$ satisfying the two zig-zag
identities:

$$
\begin{aligned}
\rho_X \circ (\mathrm{id}_X \otimes \mathrm{ev}) \circ \alpha_{X, X^\vee, X} \circ (\mathrm{coev} \otimes \mathrm{id}_X) \circ \lambda_X^{-1} &= \mathrm{id}_X,\\
\lambda_{X^\vee} \circ (\mathrm{ev} \otimes \mathrm{id}_{X^\vee}) \circ \alpha_{X^\vee, X, X^\vee}^{-1} \circ (\mathrm{id}_{X^\vee} \otimes \mathrm{coev}) \circ \rho_{X^\vee}^{-1} &= \mathrm{id}_{X^\vee}.
\end{aligned}
$$

When $M$ carries a symmetric braiding $S : \mathrm{SymmetricMonoidalCat1}\; M$
($\beta_{Y,X} \circ \beta_{X,Y} = \mathrm{id}_{X \otimes Y}$), twisting by
$\beta_{X, X^\vee}$ exhibits $X$ symmetrically as the dual of $X^\vee$ via
$\mathrm{symmBidualCoev} = \beta_{X, X^\vee} \circ \mathrm{coev}$ and
$\mathrm{symmBidualEv} = \mathrm{ev} \circ \beta_{X, X^\vee}$.
<!-- evidence:VOL1-CH10-DUALIZABLE-SNAKE-BIDUAL -->

## 10.2 Symmetric Monoidal Trace Cyclicity and the Dennis Trace into $HH_0(A)$

For an endomorphism $f : X \to X$ of a dualizable object $(X, D)$ in a symmetric
monoidal category $(M, S)$, its **categorical trace** (`symMonTrace`) and
**Euler dimension** (`symMonDim`) live in the commutative endomorphism monoid of
the monoidal unit $\mathrm{End}_M(\mathbb{I})$:

$$
\mathrm{tr}_D(f)
\;:=\;
\mathrm{ev}_X \circ \beta_{X, X^\vee} \circ (f \otimes \mathrm{id}_{X^\vee}) \circ \mathrm{coev}_X
\;:\; \mathbb{I} \longrightarrow \mathbb{I},
\qquad
\dim_D(X) := \mathrm{tr}_D(\mathrm{id}_X).
$$

Using tensor interchange (`mcTen_interchange_lr`), braiding naturality, and
dual-mate dinaturality (`DualMateCompat1`), `symMonTrace_cyclic` proves **general
categorical cyclicity** for composable morphisms $f : X \to Y$ and $g : Y \to X$:

$$
\mathrm{tr}_{D_X}(g \circ f) \;=\; \mathrm{tr}_{D_Y}(f \circ g) \quad \text{in } \mathrm{End}_M(\mathbb{I}).
$$

Over a *noncommutative* associative ring $A$ (such as $M_2(\mathbb{F}_2)$ from
[Chapter 8](#chapter-8)), naive diagonal sums $a_{11} + a_{22}$ take values in
the **zeroth Hochschild homology** $HH_0(A) = A/[A, A]$ rather than $A$ itself
([Loday 1998](#ref-loday), @stacks[09PF]). Forming `HH0Set A` as the
0-truncated HoTT pushout collapsing every commutator $ab - ba$ to $0$ yields
`hh0_cyclic`, the cyclic Dennis trace `dennisTraceMat2F2_cyclic`, and the
Morita-invariant functional `mat2HH0ToF2` $: HH_0(M_2(\mathbb{F}_2)) \to \mathbb{F}_2$
witnessing $[E_{11}] \neq [0]$ (`mat2_hh0_E11_ne_zero`).
<!-- evidence:VOL1-CH10-SYMM-TRACE-AND-DENNIS-HH0 -->

## 10.3 Projective $\leftrightarrow$ Dualizable $R$-Modules and $\mathbb{Z}/2\mathbb{Z}$ Non-Dualizability (`NC-16b` Part 1)

Let $R$ be a commutative ring (`CommRing1`, @vol0[chapter-21]) and $P$ an
$R$-module (`RMod1 R`). A **finite dual basis** (`DualBasisDatum1 R P`) of rank
$n$ consists of vectors $x_0, \dots, x_{n-1} \in P$ and $R$-linear functionals
$\xi_0, \dots, \xi_{n-1} : P \to R$ such that every $p \in P$ expands as

$$
p \;=\; \sum_{i=0}^{n-1} \xi_i(p) \cdot x_i.
$$

Packing $(\xi_0(p), \dots, \xi_{n-1}(p))$ into $s : P \to R^{\oplus n}$ and
evaluating $\sum_i r_i x_i$ as $r : R^{\oplus n} \to P$ proves:

1. **Dualizable $\implies$ Finitely Generated Projective (`dualizableRMod_implies_fgProjective`):**
   every module with a finite dual basis is an $R$-linear retract
   $r \circ s = \mathrm{id}_P$ of $R^{\oplus n}$ (@vol0[chapter-14], @stacks[09SF]);
2. **Finitely Generated Projective $\implies$ Dualizable (`fgProjective_implies_dualizableRMod`):**
   conversely, pulling the standard coordinate basis $(e_i, \pi_i)$ of
   $R^{\oplus n}$ across a retract $(s, r)$ constructs an explicit finite dual
   basis $(r(e_i),\; \pi_i \circ s)$ on $P$ (@ha[7.2.2.7] / @kerodon[01CJ] /
   @stacks[0593] / @mathlib[RingTheory.Finiteness.Projective]); and
3. **Torsion Non-Dualizability (`z2_not_dualizable_over_Z`, `NC-16b` Part 1):**
   over $R = \mathbb{Z}$, every $\mathbb{Z}$-linear map $\xi : \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}$
   is identically zero (`z2_to_int_linear_is_zero`), so any putative snake
   expansion $\sum_i \xi_i(\bar{1}) \cdot x_i$ evaluates to $\bar{0} \neq \bar{1}$,
   refuting dualizability of $\mathbb{Z}/2\mathbb{Z}$ into `Empty`!
<!-- evidence:VOL1-CH10-PROJECTIVE-DUALIZABLE-AND-NC16B1 -->

## 10.4 Verified Literate `.en` Session

```en
import HigherAlgebra.DualizabilityTrace

#check HigherAlgebra.DualityDatum1
#check HigherAlgebra.symMonTrace_cyclic
#check HigherAlgebra.HH0Set
#check HigherAlgebra.dennisTraceMat2F2_cyclic
#check HigherAlgebra.mat2_hh0_E11_ne_zero
```

```en
#check HigherAlgebra.dualizableRMod_implies_fgProjective
#check HigherAlgebra.fgProjective_implies_dualizableRMod
#check HigherAlgebra.projectiveEndoTrace_regular_id
#check HigherAlgebra.z2_to_int_linear_is_zero
#check HigherAlgebra.z2_not_dualizable_over_Z
#print axioms HigherAlgebra.symMonTrace_cyclic
#print axioms HigherAlgebra.z2_not_dualizable_over_Z
```

Attempting to forge a non-zero $\mathbb{Z}$-linear dual functional
$\mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}$ sending $\bar{1} \mapsto 1 \in \mathbb{Z}$
is deterministically rejected (`NC-16b` Part 1):

```en invalid
-- NC-16b Part 1: 1 + 1 = 2 != 0 in Z, so Z/2Z -> Z cannot send true -> 1!
def forgedZ2DualFunctional : HigherAlgebra.Z2ToZLinear :=
  (fun (b : Bool) => if b then Int.ofNat 1 else Int.ofNat 0,
    (rfl, fun x y => rfl))
```
