<a id="chapter-14"></a>

# Chapter 14. Internal Dominances, Double-Negation Modalities, and Synthetic Post's Theorem

Inside Hyland's Effective Topos $\mathcal{E}\!\mathit{ff}$, classical logic reappears not
globally (where `eff_internal_lem_refuted` refutes it!), but as the subtopos of sheaves
for the **Lawvere–Tierney double-negation modality** $j_{\neg\neg}(\varphi) = \neg\neg\varphi$
(@hct[13.2], @eff[EffectiveTopos.Dominance.Internal]). Between computable decidability
and classical $\neg\neg$-truth lies the lattice of **internal dominances**: Rosolini's
$\Sigma^0_1$ semidecidable dominance, synthetic Post's theorem, countable first-return
$\Pi^0_2$ schedules (@hct[14.5]), and $C_2$-symmetry enriched witness families (@hct[14.7]).

> **Alignment Box 14.1 — Double-Negation Modality, Synthetic Post's Theorem, & $\Pi^0_2$/$C_2$ Dominances (@hct[13.2] / @hct[14.5] / @hct[14.7]).**
>
> - **Classical Recursion Textbook Post's Theorem:** Interleaves two enumerations and
>   invokes classical unbounded minimization $\mu n.\, (P(n) \lor Q(n))$.
> - **Synthetic `endash` Formulation (`Realizability.InternalDominances`, `0` axioms):**
>   `Realizability.realizNotNot` satisfies tracked unit `Realizability.realiz_dn_unit`
>   and triple-negation collapse `Realizability.realiz_triple_neg`;
>   `Realizability.rosoliniPredEmbed` embeds `SemidecProp` families into `RealizPred`;
>   and `Realizability.synthetic_post_theorem` extracts a total constructive Boolean
>   classifier `Realizability.postDecider` directly from `Computability.extractCanonicalHit`
>   with **zero Markov's Principle and zero `LEM`**.
> - **Higher Dominance Extensions:** `Realizability.Pi02Schedule` (`Realizability.pi02Holds_isProp`)
>   and `Realizability.C2WitnessSymmetry` (`Realizability.boolFlip_no_fixpoint`) extend
>   internal partiality to countable diagrams and non-trivial witness symmetries.

## 14.1 Tracked Double-Negation Modality $j_{\neg\neg}$

Because every negated predicate $\neg\varphi = (\varphi \to \bot)$ in `RealizPred` is
realized uniformly by `codeConst (CodeVal.atom 0)` whenever $\varphi$ has no realizers
(`Realizability.realizNot_of_refuted`), both $\varphi \vdash \neg\neg\varphi$
(`Realizability.realiz_dn_unit`) and $\neg\neg\neg\varphi \vdash \neg\varphi$
(`Realizability.realiz_triple_neg`) admit constant-time $1$-tick trackers in `endash`.
<!-- evidence:VOL3-CH14-DOUBLE-NEGATION-MODALITY -->

## 14.2 Synthetic Post's Theorem and $\Pi^0_2$ / $C_2$ Dominance Structure

Given positive and negative semidecidable schedules $\mathrm{pos}_S, \mathrm{neg}_S : X \to \mathsf{SemidecProp}$
for $Q(x)$ and $\neg Q(x)$ whose stagewise disjunction `Realizability.postDisjSchedule`
halts for every $x : X$, Chapter 1's `Computability.extractCanonicalHit` selects the
canonical earliest firing stage $k^*(x)$ and returns `Realizability.postDecider`
$\mathrm{pos}_S(x, k^*(x)) : \mathbf{2}$, establishing `Realizability.synthetic_post_theorem`:

$$
\bigl(\mathsf{postDecider}(x) = \mathsf{true}\bigr) \longleftrightarrow Q(x).
$$

Finally, `Realizability.Pi02Schedule` classifies countable first-return conjunctions
(`Realizability.pi02Holds_isProp`), while `Realizability.boolFlipWitnessSymmetry` and
`Realizability.boolFlip_no_fixpoint` witness fixed-point-free $C_2$ actions on higher
dominance fibers (@hct[14.5], @hct[14.7]).
<!-- evidence:VOL3-CH14-SYNTHETIC-POST-AND-PI02 -->

```en
import Realizability.InternalDominances

namespace Vol3.Ch14

theorem double_negation_and_free_c2_action :
    Prod
      (Realizability.RealizEntails
        (Realizability.realizTop Nat)
        (Realizability.realizNotNot (Realizability.realizTop Nat)))
      (forall (b : Bool), Bool.not b = b -> Empty) :=
  (Realizability.realiz_dn_unit (Realizability.realizTop Nat),
   Realizability.boolFlip_no_fixpoint)

end Vol3.Ch14
```
