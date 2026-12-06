<a id="chapter-17"></a>

# Chapter 17. Iterated `K(C₂, r)` Deloopings and the Full-Witness Classifier Obstruction

In classical 1-topos realizability ($\mathcal{E}\!\mathit{ff}$), truncating witness spaces
to $(-1)$-propositions produces a small Heyting subobject classifier $\Omega_{\mathcal{E}\!\mathit{ff}}$.
When witness spaces are promoted to untruncated $\infty$-groupoids or 1-groupoids in the
full-witness completion, two genuinely higher-dimensional phenomena appear: iterated
Eilenberg–MacLane deloopings $K(C_2, r) = \lVert \Sigma^r S^0 \rVert_r$ for arbitrary
$r : \mathbb{N}$ (@hct[15.10]), and **Sheridan's Appendix A Classifier Obstruction**
refuting the existence of a small full-witness classifier (@hct[thm:full-no-classifier],
@hct[A.1], @hct[A.2], @hct[A.3])!

> **Alignment Box 17.1 — Iterated `KC2Space` Tower, Probe Separation, & Classifier Obstructions (@hct[15.10] / @hct[thm:full-no-classifier] / @hct[A.1] / @hct[A.2] / @hct[A.3]).**
>
> - **Classical Cardinality Obstruction:** Relies on classical power-set cardinality
>   $2^\lambda > \lambda$ to show that loop groups $C_2^{\mathcal{P}(\lambda)}$ cannot
>   embed into a small classifier's loop space.
> - **Constructive Precision in `endash` (`Realizability.ClassifierObstruction`, `0` axioms):**
>   Because $(\mathbb{N} \to \mathbf{2}) \hookrightarrow \mathbb{N}$ is consistent with
>   pure intuitionistic logic without `LEM` (Bauer 2015), we formalize **both** exact
>   constructive versions alongside `Realizability.KC2Space` (`Realizability.kc2Space_isTrunc`)
>   and probe separation (`Realizability.discrete_probe_loop_trivial` vs.
>   `Realizability.circle_probe_separates_loop`):
>   1. **Localized `Grpd 0` Form (`Realizability.classifier_obstruction_localized`, @hct[A.2]):**
>      Explicitly isolates `Realizability.NoBoolPowersetInjection` on `Realizability.LoopCarrier`.
>   2. **Unconditional `0`-Axiom Stratified Form (`Realizability.classifier_obstruction_unconditional`
>      & `Realizability.prop_classifier_obstruction_unconditional`, @hct[A.3]):** Refutes
>      any small classifier $(Q : \mathsf{Grpd}(0), \mathsf{El} : Q \to \mathsf{Grpd}(0))$—even
>      restricted to `IsProp` predicates—via the `LEM`-free Lawvere–Cantor–Russell diagonal!

## 17.1 Iterated `K(C₂, r)` Deloopings and Discrete vs. `Circle` Probes

Combining pointed suspension iteration `Spectra.iterSuspPointed` (@vol0[chapter-27]) on
$(S^0, \mathsf{false}) = (\mathbf{2}, \mathsf{false})$ (`Realizability.iterSuspBool`)
with kernel `v2.1.0` `Trunc (Nat.succ r)` constructs `Realizability.KC2Space` uniformly
for all $r : \mathbb{N}$, certified $r$-truncated by `Realizability.kc2Space_isTrunc`
with `Realizability.circleEquivSuspS0` at $r = 1$. On any $0$-truncated (`IsSetGrpd`)
partitioned probe $D$, every loop $q : d = d$ maps trivially into `Circle`
(`Realizability.discrete_probe_loop_trivial`), whereas the $1$-groupoid probe `Circle`
separates `Circle.loop` from `rfl` (`Realizability.circle_probe_separates_loop`, @hct[A.1]).
<!-- evidence:VOL3-CH17-KC2-TOWER-AND-PROBES -->

## 17.2 Localized and Unconditional Full-Witness Classifier Obstructions

At fixed universe level `Grpd 0`, `Realizability.classifier_obstruction_localized` shows
that any retracted coding $(\mathsf{LoopCarrier}(Q) \to \mathbf{2}) \hookrightarrow \mathsf{LoopCarrier}(Q)$
contradicts `Realizability.NoBoolPowersetInjection`. Unconditionally across
$\mathsf{Grpd}(0) < \mathsf{Grpd}(1)$, `Realizability.no_biImp_neg` proves
$\neg(P \leftrightarrow \neg P)$ in three lines without `LEM`, yielding both
`Realizability.classifier_obstruction_unconditional` and the $(-1)$-truncated refinement
`Realizability.prop_classifier_obstruction_unconditional` (`NC-30` Part iv).
<!-- evidence:VOL3-CH17-NO-CLASSIFIER-THEOREMS -->

```en
import Realizability.ClassifierObstruction

namespace Vol3.Ch17

theorem kc2_trunc_and_probe_separation :
    Prod
      (forall (r : Nat), IsTruncFromProp (Nat.succ r) (Realizability.KC2Space r))
      ((congrArg (fun (z : Circle) => z) Circle.loop = (rfl : Circle.base = Circle.base)) -> Empty) :=
  (Realizability.kc2Space_isTrunc, Realizability.circle_probe_separates_loop)

end Vol3.Ch17
```
