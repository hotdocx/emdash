<a id="chapter-13"></a>

# Chapter 13. The Realizability Tripos, Partial Equivalence Relations, and Hyland's Effective Topos `Eff`

To pass from Higher Assemblies to a full elementary topos with power objects, subobject
classification, and exact quotients, Hyland constructed the **Effective Topos** $\mathcal{E}\!\mathit{ff}$
from the **realizability tripos** $\mathbf{P}(X) = \mathcal{P}(|A|)^X$ by adjoining
quotients of non-standard partial equivalence relations (@hct[12.3],
@eff[EffectiveTopos.Realizability.Eff]). The construction here uses
`Realizability.EffectiveTopos` for the entailment operations and
partial equivalence relations. The quotient of the represented
carrier is a set. The obstruction in Section 13.2 refutes a
specified uniform realizer of excluded middle. Constructing every
elementary topos operation on such objects and identifying the
result with the classical formulation would be a larger theorem.

> **Alignment Box 13.1 — Realizability Tripos, `SetQuot` PERs, & Failure of Internal `LEM` (@hct[12.3] / @eff[EffectiveTopos.Realizability.Eff]).**
>
> - **Classical Tripos-to-Topos Presentation:** Uses classical metatheoretic power sets
>   $\mathcal{P}(\mathbb{N})^X$ and quotients by tracked bi-implication using choice on
>   representatives.
> - **Synthetic `endash` Formulation (`Realizability.EffectiveTopos`, `0` axioms):**
>   `Realizability.RealizPred` models non-standard predicates $X \to \mathsf{CodeVal} \to \mathsf{Grpd}(0)$
>   with tracked entailment `Realizability.RealizEntails` (`Realizability.realizEntails_refl`,
>   `Realizability.realizEntails_trans`), Heyting connectives (`Realizability.realizAnd`,
>   `Realizability.realizOr`, `Realizability.realizImp`, `Realizability.realizNot`), and
>   quantifiers (`Realizability.realizExists`, `Realizability.realizForall`).
>   `Realizability.EffObject` packages tracked symmetric/transitive PERs with `SetQuot`
>   quotient sets `Realizability.EffQuotCarrier` (`Realizability.effQuotCarrier_isSet`),
>   `Realizability.effNabla`, and `Realizability.effNatObject`.
> - **Non-Collapse Soundness Guard (`NC-29b` Part 2):** `Realizability.eff_internal_lem_refuted`
>   proves `EffUniformLemRealizer -> Empty` (`0` axioms).

## 13.1 The Realizability Heyting Prealgebra and Adjoint Quantifiers

Over any base type $X : \mathsf{Grpd}(0)$, `Realizability.RealizPred` assigns a witness
family $\varphi : X \to \mathsf{CodeVal} \to \mathsf{Grpd}(0)$. Entailment $\varphi \vdash_X \psi$
(`Realizability.RealizEntails`) requires a propositionally truncated uniform tracker
transforming any realizer $r$ of $\varphi(x)$ into a halting output realizing $\psi(x)$,
forming a preorder via `Realizability.realizEntails_refl` and
`Realizability.realizEntails_trans` with projections such as `Realizability.realizAnd_proj_left`,
pullback reindexing `Realizability.realizReindex`, and quantifiers
`Realizability.realizExists` / `Realizability.realizForall`.
<!-- evidence:VOL3-CH13-REALIZABILITY-TRIPOS -->

## 13.2 `EffObject` via `SetQuot` and Refutation of Internal Excluded Middle

An object $E : \mathsf{EffObject}$ (`Realizability.EffObject`) equips $X : \mathsf{Grpd}(0)$
with a realizer-valued relation $E(x, y, r)$ carrying tracked symmetry and transitivity;
quotienting by $\lVert \Sigma_r E(x, y, r) \rVert_{-1}$ via `SetQuot` produces the exact
$0$-truncated global carrier `Realizability.EffQuotCarrier` (`Realizability.effQuotCarrier_isSet`).
Evaluating internal Excluded Middle on the halting predicate `Realizability.HaltsRealizPred`
shows that any uniform realizer $c_{\mathrm{LEM}}$ (`Realizability.EffUniformLemRealizer`)
projects via `codeFst` to a total Boolean halting decider, refuted constructively by
`Realizability.eff_internal_lem_refuted`!
<!-- evidence:VOL3-CH13-EFF-OBJECTS-AND-NOT-LEM -->

```en
import Realizability.EffectiveTopos

namespace Vol3.Ch13

theorem eff_quotient_set_and_lem_refuted :
    Prod
      (IsSetGrpd (Realizability.EffQuotCarrier Realizability.effNatObject))
      (Realizability.EffUniformLemRealizer -> Empty) :=
  (Realizability.effQuotCarrier_isSet Realizability.effNatObject,
   Realizability.eff_internal_lem_refuted)

end Vol3.Ch13
```
