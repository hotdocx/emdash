<a id="chapter-16"></a>

# Chapter 16. Atlas Tracking, Internal Church's Thesis, and Certified Loop Extraction

A hallmark of Hyland's Effective Topos $\mathcal{E}\!\mathit{ff}$ and its category of
modest assemblies is the internal validity of **Church's Thesis** (`CT`): every morphism
$f : \mathbb{N} \to \mathbb{N}$ is computed by some internal universal machine code
(@hct[15.2], @hct[15.9], @eff[EffectiveTopos.Theorems.ChurchThesis]). Equally decisive
is *which quantifier* mediates that witness: `CT` holds with $(-1)$-truncated mere
existence `PropTrunc`, whereas replacing `PropTrunc` by an **extensional index selector**
assigning canonical codes across extensionally equal functions fails constructively
(`NC-30` Part iii)!

> **Alignment Box 16.1 — Partitioned Atlases, Internal Church's Thesis, & No Extensional Selector (@hct[15.6] / @hct[15.8] / @hct[15.9] / @eff[EffectiveTopos.Theorems.ChurchThesis]).**
>
> - **Classical Realizability Metatheorem:** Proves $\mathcal{E}\!\mathit{ff} \models \mathrm{CT}$
>   externally by induction on Heyting formula interpretation.
> - **Synthetic `endash` Formulation (`Realizability.ChurchThesisExtraction`, `0` axioms):**
>   `Realizability.PartAssembly` (`Realizability.partToAssembly`,
>   `Realizability.prodPartAssembly_fst_tracked`) models projective partitioned charts.
>   `Realizability.internal_church_thesis` extracts a `PropTrunc`-wrapped universal code
>   satisfying `Realizability.ComputesNatFn` from any `AsmMorphism NatAssembly NatAssembly`,
>   paired with converse lifting `Realizability.asmOfComputableNatFn`,
>   `Realizability.churchThesis_stage_realizer_cert` (`by cas_realizer`), and universe-loop
>   parity extraction `Realizability.extractBoolLoopBit` (`Realizability.extractBoolLoopBit_uaXor`).
> - **Non-Collapse Soundness Guard (`NC-30` Part iii):** `Realizability.no_extensional_index_selector`
>   refutes `Realizability.EffExtensionalSelector` with **zero axioms, zero `LEM`, and zero
>   Markov's Principle** via `Realizability.negHaltingSpoiler`.

## 16.1 Partitioned Atlases and Internal Church's Thesis on `NatAssembly`

On a partitioned assembly `Realizability.PartAssembly`, every element $x : X$ carries a
deterministic code $\mathrm{codeOf}(x)$, making chart overlaps computable in $1$ tick
(`Realizability.prodPartAssembly_fst_tracked`, @hct[15.6]). Because `Realizability.NatAssembly`
assigns each $n : \mathbb{N}$ the unique realizer $\mathsf{atom}(n)$, applying `PropTrunc.map`
to the tracker witness of any $f : \mathsf{AsmMorphism}(\mathsf{NatAssembly}, \mathsf{NatAssembly})$
yields `Realizability.internal_church_thesis`:

$$
\prod_{f : \mathsf{Asm}(\mathbb{N}, \mathbb{N})}
\left\lVert
  \sum_{e : \mathsf{CodeVal}}
  \prod_{n : \mathbb{N}}
  \sum_{k : \mathbb{N}}
  \mathsf{evalUniv}(k, e, \mathsf{atom}(n)) = \mathsf{some}\bigl(\mathsf{atom}(f_0(n))\bigr)
\right\rVert_{-1}.
$$
<!-- evidence:VOL3-CH16-INTERNAL-CHURCH-THESIS -->

## 16.2 Refutation of Extensional Index Selectors and Loop Parity Extraction

Why cannot `PropTrunc` in `Realizability.internal_church_thesis` be strengthened to an
extensional index selector `Realizability.EffExtensionalSelector`? Whenever $(e, x)$
fails to halt, function extensionality (`funext`) identifies `haltsUnivSchedule e x` with
`Realizability.falseSchedule` (`Realizability.haltsSchedule_eq_falseSchedule_of_no_halt`),
forcing any extensional selector $\mathrm{sel}$ to assign equal indices $\mathrm{sel}(S_{e,x}) = \mathrm{sel}(\bot)$.
Consequently, testing index equality with $\mathrm{sel}(\bot)$ decides *non-halting*
$\neg\mathsf{Halts}(e, x)$, which `Realizability.negHaltingSpoiler_contradiction` refutes
constructively (`Realizability.no_extensional_index_selector`). Meanwhile, on tracked
Boolean universe loops `Realizability.uaXor`, `Realizability.extractBoolLoopBit` recovers
the underlying parity bit directly via `coe` (`Realizability.extractBoolLoopBit_uaXor`).
<!-- evidence:VOL3-CH16-NO-EXTENSIONAL-SELECTOR -->

```en
import Realizability.ChurchThesisExtraction

namespace Vol3.Ch16

theorem internal_ct_and_no_selector :
    Prod
      (PropTrunc
        (Sigma (e : Computability.CodeVal),
          Realizability.ComputesNatFn
            e
            (Realizability.asmId Realizability.NatAssembly).fst))
      (Realizability.EffExtensionalSelector -> Empty) :=
  (Realizability.internal_church_thesis (Realizability.asmId Realizability.NatAssembly),
   Realizability.no_extensional_index_selector)

end Vol3.Ch16
```
