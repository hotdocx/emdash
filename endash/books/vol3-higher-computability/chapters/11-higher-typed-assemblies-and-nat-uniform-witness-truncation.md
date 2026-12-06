<a id="chapter-11"></a>

# Chapter 11. Higher Typed Assemblies, Diagram Realizability, and `Nat`-Uniform Witness Truncation

Classical realizability defines an **assembly** over a PCA $A$ as a set $X$ equipped
with a multi-valued relation $\Vdash \subseteq |A| \times X$ such that every $x \in X$
possesses at least one realizer. Two hidden truncations sit inside that classical
definition: the carrier $X$ is forced to be $0$-truncated, and the realizer predicate
$r \Vdash x$ is forced to be $(-1)$-truncated (`IsProp`). When $X$ or its witness
fibers $R(r, x)$ are promoted to $\infty$-groupoids, computational trackers can witness
not merely *that* an element is realized, but *which homotopy path* connects realizability
proofs (@hct[11.2], @hct[11.1], @eff[EffectiveTopos.Assemblies.Basic]).

In `Realizability.HigherAssemblies`, we construct Higher Assemblies over
`Computability.CodeVal` with untruncated witness spaces $R : \mathsf{CodeVal} \to X \to \mathsf{Grpd}(0)$,
`PropTrunc` inhabitation, tracked morphism composition, finite products, modest
assemblies, and `Nat`-uniform witness reflection $\mathcal{D}_{\le d-1}$ via kernel
`Trunc d`, paired with both `NC-29b` coverage/truncation obstructions.

> **Alignment Box 11.1 — Higher Assemblies, `Trunc d` Reflection, & Witness Obstructions (@hct[11.2] / @hct[11.1] / @eff[EffectiveTopos.Assemblies.Basic]).**
>
> - **Classical Set Assemblies:** Restrict $R(r, x)$ to truth values in $\{\top, \bot\}$
>   and cannot express `Nat`-indexed truncation towers across arbitrary finite homotopy heights.
> - **Synthetic `endash` Formulation (`Realizability.HigherAssemblies`, `0` axioms):**
>   `Realizability.Assembly` packages $(X, R, \mathrm{inh})$ with tracked morphisms
>   `Realizability.AsmMorphism` (`Realizability.asmId`, `Realizability.asmComp`),
>   `Realizability.ProdAssembly`, `Realizability.NatAssembly` (`Realizability.natAssembly_isModest`),
>   codiscrete `Realizability.NablaAssembly`, and `Nat`-uniform reflection
>   `Realizability.truncWitnessAssembly` with unit `Realizability.truncWitnessUnit`.
> - **Non-Collapse Soundness Guards (`NC-29b` Parts 1 & 3):**
>   1. `Realizability.diagram_assembly_parity_obstruction` proves pointwise tracked
>      splitting on $C_4 \to C_2$ while refuting homomorphic diagram splitting (`-> Empty`).
>   2. `Realizability.circle_witness_not_set_factorable` proves that `Circle`-valued
>      witness identity fails to factor through 0-truncated `Trunc 1 Circle` (`-> Empty`).

## 11.1 Higher Assemblies, Tracked Morphisms, and Modest Spaces

An object $X : \mathsf{Assembly}$ (`Realizability.Assembly`) consists of a carrier
$X_0 : \mathsf{Grpd}(0)$, a witness family $R_X : \mathsf{CodeVal} \to X_0 \to \mathsf{Grpd}(0)$,
and propositional inhabitation $\prod_{x : X_0} \lVert \Sigma_{r : \mathsf{CodeVal}} R_X(r, x) \rVert_{-1}$.
A morphism $f : \mathsf{AsmMorphism}(X, Y)$ (`Realizability.AsmMorphism`) pairs a map
$f_0 : X_0 \to Y_0$ with a truncated uniform tracker
$\lVert \Sigma_{t : \mathsf{CodeVal}} \mathsf{TracksMap}(X, Y, f_0, t) \rVert_{-1}$.
Identity (`Realizability.asmId`) is tracked by `codeId` in $1$ tick, sequential
composition (`Realizability.asmComp`) composes trackers via `codeComp` and `PropTrunc.bind`,
and `Realizability.natAssembly_isModest` proves modesty (`Realizability.IsModestAssembly`)
of `Realizability.NatAssembly`.
<!-- evidence:VOL3-CH11-HIGHER-ASSEMBLIES-AND-MODESTY -->

## 11.2 `Nat`-Uniform Witness Truncation and Diagram/Loop Obstructions

Applying kernel $(d - 1)$-truncation (`Trunc d`) fiberwise to $R_X(r, x)$ defines the
uniform reflection functor `Realizability.truncWitnessAssembly` for every $d : \mathbb{N}$
(@hct[11.1]): at $d = 0$ it recovers classical propositional realizability, at $d = 1$
set-valued witnesses, and at $d = 2$ groupoid witnesses. Crucially,
`Realizability.circle_witness_not_set_factorable` proves that `Circle`-enriched
witnesses (`Realizability.CircleWitnessAssembly`) cannot retract through `Trunc 1 Circle`,
and `Realizability.diagram_assembly_parity_obstruction` separates pointwise coverage from
homomorphic diagram coverage (@hct[11.2]).
<!-- evidence:VOL3-CH11-TRUNC-REFLECTION-AND-OBSTRUCTIONS -->

```en
import Realizability.HigherAssemblies

namespace Vol3.Ch11

theorem nat_assembly_modest_and_circle_witness_separated :
    Prod
      (Realizability.IsModestAssembly Realizability.NatAssembly)
      ((Sigma (f : Trunc 1 Circle -> Circle), forall (z : Circle), f (Trunc.in 1 Circle z) = z) -> Empty) :=
  (Realizability.natAssembly_isModest, Realizability.circle_witness_not_set_factorable)

end Vol3.Ch11
```
