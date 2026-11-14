# Horizontal composition under higher duality and Cartesian inclusion

Status: qualified non-library higher-dual composition and Cartesian inclusion,
2026-11-14. Production sources are unchanged.
Parent: [identity-section qualification](../identity_section_action/README.md).

The first candidate generalized the existing Cartesian horizontal inclusion
from literal pairs to arbitrary product inputs, using their existing
projections. Its reference and controls pass (112.753s baseline, 105.040s
candidate), including opaque-product identity components and distinct cell
data. Warning inventories are unchanged after mapping owner lines. However,
the original native equation remains exactly unchanged (257.840s), so this
pair-guard change alone was not accepted as a reconstruction repair.

The residual uses the higher-reversed coefficient R(Cat_cart). The kernel
already computes composition of 1-arrows in R(A), but the whole composition
functor and its Hom-action projections had no corresponding case. Since
Hom_R(A)(x,y) = O(Hom_A(x,y)), their whole reference is

```text
m_R(A) : O(Hom_A(W,X)) × O(Hom_A(X,Z)) → O(Hom_A(W,Z))
m_R(A) = O(m_A).
```

The reference is constructed from existing total duality. It typechecks,
recovers the old object action, and reverses the higher arrow's endpoints
while retaining the arrow itself (115.750s). The candidate installs this as
defining computation of the existing higher-dual category constructor, at
the whole functor, whole Hom-action and capped action owners. It is not a whole
equality inferred from the old object equation.

The capped owner also now uses `Obj(Hom_cat …)`, matching `fapp1_fapp0`, rather
than an injective Hom-alias result. This preserves the mathematical type while
allowing dual endpoints to reduce before inversion of the alias. The original
direct controls then pass (113.372s): whole/capped projections, involution,
Cartesian inclusion after reversal, and retained nonidentity data. No
identification of R(A) with A, product eta, or strictness of ambient lax cells
is introduced. The initial inferred-carrier failures, unsuccessful typed-view
attempt and a caught declaration-authoring error remain recorded separately.

The Cartesian generalization is used together with this constructor ladder
so that included higher action remains observable at opaque product inputs.
The complete 437-input nerve scope passes with subject reduction in 543.291s /
1,391,588 KiB at 1200s/2GiB, receipt
`20261114T124632Z-bb13da785a1141e5ad1616108ef76ce8`. All 432 parent inputs are
retained and only the copied core changes. The original higher-cell normal
form Ω is preserved. Six new reports concern higher-duality involution;
the whole involution and actual projection orders are checked. The result-type
correction removes older reports. The full mapped inventories are recorded
in `warning_review.json`, without a global confluence claim.

The unchanged native moving-filler theorem still fails (233.624s /
1,527,012 KiB, 450s/3GiB), but the residual now gets past the previous Cartesian
composition expression. Full normalization on the final source completes in 257.997s / 1,648,632 KiB
(62 inputs, 450s/3GiB; 20.34s in normalization). Its output is 16,554 bytes,
down from 20,007 bytes, but is still not the original filler. It begins with
`tapp0_fapp0(..., strict_transfor(id(Functor_cart_cat …)...))`; the existing
identity-inclusion rule repeats inferred outer annotations. Inspect that
actual guard first. Later dual mapping of `Const_transf` remains separately.
The exact normal-form digest and next owner are in `raw_normal_form.json`. No operational equality-proof payload
is added. Whole reconstruction, required degeneracies and production/frontend
integration remain open.

`python3 replay.py --assemble-only` verifies the exact selected source;
`python3 replay.py` runs the coupled scope. Other modes retain the independent
reference, local controls and failed alternatives. The current native theorem
is `--mode raw-dual`; `--mode raw-normal-form` checks the exact diagnostic
output. Neither diagnostic is relabelled as a reconstruction proof.
