<a id="chapter-5"></a>

# Chapter 5. Coherent Search Problems and $S^1$, $C_4 \to C_2$, & $K(\mathbb{Z}, 2)$ Obstructions

On discrete sets, if a decidable family of search problems is pointwise solvable across
every parameter, a solution selector can often be assembled stage by stage. Once
parameters and witnesses inhabit **higher groupoids**, however, a fundamentally new
phenomenon emerges: **homotopical coherence obstructions** (@hct[3.2], @hct[3.5],
@hct[3.6], @hct[5.3]). A search problem may be solvable at $0$-truncation—or admit a
set-level section pointwise—while every continuous or groupoid-coherent global solver is
provably refuted (`-> Empty`).

In `Computability.CoherentSearch`, we pair **positive space-branching $W$-type dialogue
trees** (`Computability.SearchTree`) and their Brouwer–Escardó finite-query continuity
theorem (`Computability.evalSearchTree_agree_on_queried`) with **machine-checked
coherence obstructions** on `Circle`, the parity cover $C_4 \to C_2$, and the
simply-connected Postnikov target $K(\mathbb{Z}, 2) := \lVert \Sigma S^1 \rVert_2$
(`Computability.KZ2Space`).

> **Alignment Box 5.1 — Space-Branching Dialogue Trees & Homotopical Search Obstructions (@hct[5.3] / @hct[3.5] / @hct[3.6]).**
>
> - **Classical Kleene Associates:** Dialogue trees over Baire space $\mathbb{N}^\mathbb{N}$
>   encode branching via numerical sequence codes, restricting query responses to discrete sets.
> - **Synthetic `endash` Formulation (`Computability.CoherentSearch`, `0` axioms):**
>   `Computability.SearchTree` uses kernel `WType` to branch natively over arbitrary
>   response spaces $R(q) : \mathsf{Grpd}(0)$ (such as `Circle` in
>   `Computability.circleAskTree`) and proves exact modulus-of-continuity agreement
>   (`Computability.evalSearchTree_agree_on_queried`) over Boolean oracles.
> - **Non-Collapse Coherence Obstructions (`NC-28a` Part 3):**
>   1. `Circle` is $0$-connected (`Computability.circle_trunc1_connected`), yet admits
>      no coherent global section of $\mathbf{1} \to S^1$
>      (`Computability.circle_coherent_section_obstruction : ... -> Empty`).
>   2. Parity projection $C_4 \to C_2$ splits as a map of sets
>      (`Computability.paritySetSection_splits`), yet admits **no** homomorphic section
>      (`Computability.c4_c2_hom_section_obstruction : ... -> Empty`).

## 5.1 Space-Branching `WType` Question Trees and Modulus Continuity

Given query space $Q : \mathsf{Grpd}(0)$, response family $R : Q \to \mathsf{Grpd}(0)$,
and answer space $A : \mathsf{Grpd}(0)$, a **well-founded dialogue tree**
(`Computability.SearchTree`) is an element of

$$
\mathsf{SearchTree}(Q, R, A)
:= \mathsf{WType}\bigl(A + Q,\ \mathrm{inl}(\_) \mapsto \mathsf{Empty} \mid \mathrm{inr}(q) \mapsto R(q)\bigr).
$$

Evaluating $t : \mathsf{SearchTree}(Q, R, A)$ against an oracle
$\omega : \prod_{q : Q} R(q)$ via `Computability.evalSearchTree` reduces lazy higher-dimensional
branches in $O(1)$ head steps (`Computability.eval_circleAskTree_base`). When responses
are Boolean ($R(q) = \mathbf{2}$), `Computability.queriedPoints` extracts the exact
finite list of queries visited along $\omega_1$, and `Computability.evalSearchTree_agree_on_queried`
proves Brouwer–Escardó continuity: whenever $\omega_1$ and $\omega_2$ agree on
$\mathsf{queriedPoints}(t, \omega_1)$, $\mathsf{evalSearchTree}(t, \omega_1) = \mathsf{evalSearchTree}(t, \omega_2)$.
<!-- evidence:VOL3-CH5-WTYPE-MODULUS-CONTINUITY -->

## 5.2 Coherent Search Obstructions on $S^1$, $C_4 \to C_2$, and $K(\mathbb{Z}, 2)$

Along a map $i : K \to L$, a global coherent solver (`Computability.CoherentSection`)
must supply $s : L \to K$ together with a continuous family of paths
$\prod_{y : L} \bigl(i(s(y)) =_L y\bigr)$. Composable solvers paste vertically via
`Computability.composeCoherentSections`, but nontrivial fundamental and higher homotopy
groups obstruct global Lifting:

1. **Connected Circle Obstruction (@hct[3.6]):** Using `JoinSpectra.circle_free_map_equiv`
   from @vol0[chapter-32] and `Trunc.isTrunc 1 Circle`, `Computability.circle_trunc1_connected`
   proves $\forall x : S^1,\, \lvert x \rvert_0 = \lvert \mathsf{base} \rvert_0$ in
   `Trunc 1 Circle`. Nevertheless, any coherent section of $\star \mapsto \mathsf{base}$
   contracts $S^1$ to an $h$-proposition and hence an $h$-set, refuted by
   `Computability.circle_coherent_section_obstruction`.
2. **Parity Groupoid Cover Obstruction (@hct[3.5]):** On $C_4 = \mathbf{2} \times \mathbf{2}$
   with mod-$4$ addition `Computability.addFin4`, parity `Computability.parityMod2` has a
   set-level section `Computability.paritySetSection`, yet every group homomorphism
   $s : C_2 \to C_4$ satisfies $2 \cdot s(1) = s(0) = 0 \neq 2$, yielding
   `Computability.c4_c2_hom_section_obstruction`.
3. **Simply-Connected Postnikov Target $K(\mathbb{Z}, 2)$ (@hct[3.6]):** Bridging to
   @vol1[chapter-1] (`HoTT.Spectra`), `Computability.KZ2Space` constructs
   $\lVert \Sigma S^1 \rVert_2 = \mathsf{Trunc}(3, \Sigma S^1)$ with certified
   $2$-truncation witness `Computability.kz2Space_is_2_truncated`, demonstrating that
   coherence obstructions persist even when $\pi_0$ and $\pi_1$ vanish!
<!-- evidence:VOL3-CH5-CIRCLE-C4-KZ2-OBSTRUCTIONS -->

```en
import Computability.CoherentSearch

namespace Vol3.Ch5

def twoBitTree : Computability.SearchTree Nat (fun _ => Bool) Nat :=
  Computability.SearchTree.ask 0 (fun b0 =>
    if b0 then Computability.SearchTree.ask 1 (fun b1 =>
      if b1 then Computability.SearchTree.leaf 3 else Computability.SearchTree.leaf 2)
    else Computability.SearchTree.leaf 0)

theorem finite_query_list_exact :
    Computability.queriedPoints twoBitTree (fun _ => true) = [0, 1] := rfl

theorem circle_pointwise_trunc0_yet_no_section :
    Prod
      (forall (x : Circle), Trunc.in 1 Circle x = Trunc.in 1 Circle Circle.base)
      (Computability.CoherentSection (fun (_ : Unit) => Circle.base) -> Empty) :=
  (Computability.circle_trunc1_connected, Computability.circle_coherent_section_obstruction)

end Vol3.Ch5
```
