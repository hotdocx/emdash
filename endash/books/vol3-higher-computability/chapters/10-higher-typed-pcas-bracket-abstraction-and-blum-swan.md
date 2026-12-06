<a id="chapter-10"></a>

# Chapter 10. Higher Typed PCAs, Combinatory Completeness, and Binary $\mathcal{K}_1$ Conjugacy

Classical realizability rests on **Partial Combinatory Algebras (PCAs)**—0-truncated sets
$A$ equipped with a partial binary application $A \times A \rightharpoonup A$ and
combinators $\mathsf{K}, \mathsf{S}$ satisfying Schönfinkel's equations. When realizers
themselves carry higher homotopy paths (such as winding numbers on `Circle` or groupoid
symmetries), 0-truncating the realizer carrier destroys path-level tracking information
(@hct[10.3], @eff[EffectiveTopos.PCA.Basic]).

In `Computability.HigherPCA`, we lift PCAs natively to **untruncated $\infty$-groupoids**
`A : Grpd(0)` using Chapter 1's partiality monad `Computability.Part`, prove the
homotopical identity law $((\mathsf{S} \cdot \mathsf{K}) \cdot \mathsf{K}) \cdot x \Downarrow x$,
construct a genuine non-$h$-set combinatory carrier over `Circle`, implement
Schönfinkel–Turner bracket abstraction (@hct[10.4]) with LCF `by cas_pca` reduction
certificates, and establish both **inner-port opacity separation** (@hct[10.8]) and
**Blum–Swan stage realization** via `by cas_realizer` (@hct[10.7]).

> **Alignment Box 10.1 — Untruncated Higher PCAs, Bracket Abstraction, & Opacity Separation (@hct[10.3] / @hct[10.4] / @hct[10.8] / @hct[10.7]).**
>
> - **Classical Set-Level PCAs:** Require the carrier $|A|$ to be a discrete set and
>   treat partial application relational-set-theoretically.
> - **Synthetic `endash` Formulation (`Computability.HigherPCA`, `0` axioms):**
>   `Computability.HigherPCA` equips any untruncated $A : \mathsf{Grpd}(0)$ with
>   $\mathrm{app} : A \to A \to \mathsf{Part}(A)$ and coherent witnesses `k_step1`,
>   `k_step2`, `s_step1`, `s_step2`, `s_step3`, proving `Computability.higherPCA_i_law`.
>   `Computability.FreeCombCarrier` embeds `Circle` as a judgmental retract, proving
>   `Computability.circleFreeComb_not_isSet : IsSetGrpd (FreeCombCarrier Circle) -> Empty`.
> - **LCF `cas_pca` / `cas_realizer` & `NC-29a` Part 3:**
>   `Computability.abstractVar` compiles open terms into $\mathsf{S}, \mathsf{K}$
>   combinators (`Computability.skiIdentity_pca_cert`, `Computability.skiCompose_pca_cert`),
>   `Computability.opaque_port_not_unbounded_pca` refutes isomorphism between
>   literal-bounded inner-port subalgebras and $\mathcal{K}_1$, and
>   `Computability.blumSwanStage_realizer_cert` synthesizes padded stage witnesses via
>   `by cas_realizer`.

## 10.1 Untruncated Homotopy PCAs and Non-Set `Circle` Carriers

For $p : \mathsf{Part}(A)$ and $v : A$, let $\mathsf{EvalTo}(p, v) := \Sigma_{h : \mathsf{Halts}(p.\mathrm{fst})} (p.\mathrm{snd}(h) =_A v)$
(`Computability.EvalTo`). Propositional contractibility of `Computability.Halts` ensures
deterministic uniqueness `Computability.evalTo_unique` even when $A$ has non-trivial
fundamental group! Setting $\mathsf{I}_P := (\mathsf{S} \cdot \mathsf{K}) \cdot \mathsf{K}$
(`Computability.higherPCA_iComb`), `Computability.higherPCA_i_law` instantiates `s_step3`
at $(\mathsf{K}, \mathsf{K}, x)$ to prove $\mathsf{EvalTo}(\mathsf{I}_P \cdot x,\, x)$
across every `Computability.HigherPCA`. Moreover, `Computability.FreeCombCarrier` freely
adjoins combinatory constructors to `Circle` with retraction `Computability.freeCombProject`,
refuting 0-truncation via `Computability.circleFreeComb_not_isSet`.
<!-- evidence:VOL3-CH10-UNTRUNCATED-HIGHER-PCA -->

## 10.2 Bracket Abstraction, Inner-Port Opacity, and Blum–Swan Realizers

Representing open combinatory expressions in `Computability.CombTerm`,
`Computability.abstractVar` performs Schönfinkel–Turner abstraction $[v]\, t$, verified
alongside LCF-certified combinatory reductions `Computability.skiIdentity_pca_cert` and
`Computability.skiCompose_pca_cert` (`by cas_pca`). Finally,
`Computability.opaque_port_not_unbounded_pca` proves that any inner-port applicative
algebra with a finite literal ceiling (`Computability.BoundedLiteralPortAlgebra`) cannot
surject onto unbounded numerals (`NC-29a` Part 3, @hct[10.8]), while
`Computability.blumSwanStage_realizer_cert` synthesizes computable stage padding via
`by cas_realizer` (@hct[10.7]).
<!-- evidence:VOL3-CH10-BRACKET-OPACITY-AND-BLUM-SWAN -->

```en
import Computability.HigherPCA

namespace Vol3.Ch10

theorem unit_pca_identity_halts :
    Computability.EvalTo
      (Computability.TrivialUnitPCA.app (Computability.higherPCA_iComb Computability.TrivialUnitPCA) tt)
      tt :=
  Computability.higherPCA_i_law Computability.TrivialUnitPCA tt

theorem circle_combinatory_carrier_has_nontrivial_loops :
    IsSetGrpd (Computability.FreeCombCarrier Circle) -> Empty :=
  Computability.circleFreeComb_not_isSet

end Vol3.Ch10
```
