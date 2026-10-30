# Cartesian duality projections and intrinsic naturality

Date: 2026-10-30
Status: isolated duality and normality interactions qualified; native section/index reconstruction remains open
Owner: [native implementation outline](../../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact sources, owner positions, receipts and warnings](../verification.json)
Parent: [fixed-postcomposition extraction](../postcomp_extraction/README.md)

Current continuation: [defined section composition](../section_composition/README.md) supersedes the provisional runtime-head preservation decision below; this audit retains its original evidence.

## Existing whole action, completed projections

The core already declares

```text
CoAbove2_func_func(A,B) : R(Cart(A,B)) → Cart(R(A),R(B)).
```

The [projection ladder](cart_dual_transfor_owner.lpfragment) adds
CoAbove2_transf as its stable transformation component, following Op_transf.
Its identity/composition clauses and [whole/capped arrow action](cart_dual_transfor_action.lpfragment)
retain the original transformation data. Its Hom action uses total reversal,
as required by Hom_R(A)(x,y)=O(Hom_A(x,y)). The existing composite
TotalOp_cart_func_func now exposes its components through these projections.

The whole tapp1 projection describes variation in source-category arrows.
The mapping-category Hom action remains available, but its component formula
on arbitrary modifications of ε is not qualified by this tranche. Full
operator involution/coherence is also a separate promotion obligation.

This consumes the existing Cartesian Hom. It does not admit ordinary lax
transformations to a same-profile R action. The corrected negative typing
control checks that distinction; the original malformed type annotation is
not counted as a successful control. Reconstructible outer indices in the
identity/composition patterns use underscores. The earlier redundant-index
variant is retained for its exact source/warning comparison.

## Total duality of the actual laxity cell

The native consumer then reached the intrinsic naturality of TotalOp_transf.
For ε:F⇒G and p:x→y, write

```text
post = G[p] ∘ ε[x],     pre = ε[y] ∘ F[p]
λ_ε(p) : post ⇒ pre.
```

For εᴼ:O(G)⇒O(F), the corresponding cell reads pre⇒post in the reversed Hom.
Its underlying cell is the original λ_ε(p), with no inverse or independent
witness supplied. The [typed reading and computation](total_laxity_owner.lpfragment)
use the existing intrinsic-cell owner. Small identity readers use equal
object classifiers; they do not identify a category with its opposite or
carry an equality proof. Writing original composites before reading them
in the dual classifier avoids the earlier misleading B≐O(B) inference goals.

The [endpoint view](total_post_endpoint_view.lpfragment) preserves the
postcomposition and ordinary pre/right runtime heads. Its side conditions
retain the original functor, arrow, endpoints and actual component ε[y].
The same-carrier wrong-component check fails as intended.

The first identity pattern worked for an abstract base but did not fire
after the native Sigma base normalized. The [source-tagged clause](total_laxity_source_identity.lpfragment)
ties the identity to the actual intrinsic source. It does not accept an
identity from an unrelated category. The native replay confirms this clause
is used: the residual advances from TotalOp_transf extraction to the
original section's index action.

## Recovered prerequisite, not a new unit theory

A unit check exposed a missing assembly dependency. The earlier cubical
[normality audit](../../../reverse_verification.json) had qualified these
clauses in receipt `20261027T175714Z-168948e925eb4fdf870cb4d75e7df49d`, but the
simplex continuation did not include them. This tranche reuses the eight
existing fragments at their recorded owners: generic/terminal intrinsic
units, whole extraction, identity-modification joins and the named
postcomposition unit. No new normality classifier or nonidentity strictness
assumption is introduced.

The [unit](unit_controls.lpfragment), [overlap](unit_overlap.lpfragment) and
[noncollapse](unit_noncollapse.lpfragment) reviewers retain their original
mathematical bodies; only imports are adapted. The previously failing unit
assertion remains in the final qualification and now passes. The mode
duality-before-units reproduces the omission rather than hiding it by removing
or weakening the assertion.

## Evidence and remaining work

- Focused qualification: **62 inputs, 72.691s / 339,308 KiB**, receipt
  `20261030T025535Z-58d54704991f47249fd07d278494dd35`.
- Coupled native qualification: **166 inputs, 136.757s / 1,486,596 KiB**,
  receipt `20261030T025858Z-7949fdc4491d4522a2e5393a917019f8`.
- Final native tail comparison: **failed**, 53.387s, receipt
  `20261030T030513Z-d557f9cb296142c1bd49bcb6295deb08`.

The coupled warning comparison has 112 net additional critical-pair reports,
unchanged replaceable-pattern count and no parser issue. The recorded families
are Cartesian action/projection/unit/composition and the reused intrinsic
unit interactions. Typed generic, terminal, identity, higher-action and
noncollapse controls pass. Broader runtime confluence and production promotion
remain unqualified. The raw focused-scope warning delta also includes added
imports; it must not be treated as a count of new-rule interactions.

The remaining native expression contains fdapp1_int_presheaf_arrow applied
to section_postcomp_sec, retaining the original higher input. Next inspect
the **whole intrinsic/index action of section postcomposition**, using the
existing Pi/Functord and displayed-composition owners. Preserve the section
runtime head. No rule asserts the nerve inverse, and no operational map
accepts an equality payload. The whole native restriction, second walking
inverse and remaining simplicial/cubical inverse/index obligations remain open.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode duality-qualified
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode duality-integration --assemble-only
```

The focused scope uses 180s/2GiB; the coupled scope uses the existing measured
300s/2GiB allowance. Serialization, file limits, subject reduction and no swap
remain enabled. Separate modes retain the missing-projection, missing-cell,
missing-endpoint, normalized-identity and missing-unit boundaries. Exact hashes
are checked before assembly. Production sources, main and frontend pins are
unchanged; this is an audit candidate, not production promotion.
