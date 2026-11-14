# Geometric cubical coefficients on the current source state

Status: qualified non-library geometric coefficient action and combined-source integration, 2026-11-13.
Current parent: [native cubical coefficients](../coefficient_actions/README.md).
Cubical reference: [selected inverse package](../inverse_assembly_review/README.md).

## Source integration

The source assembly keeps all 278 current-parent inputs unchanged, imports
106 previously missing cubical inputs, and retains the current versions of
the three reviewed shared files. The [inventory](source_integration.json)
records every imported hash and each retained version. Both parent scopes
are checked together; the earlier cubical receipt is not treated as evidence
for this combined state.

## Geometric action

At every internal degree n, the coefficient is the existing whole oplax
diagram operation for `nerve_geometric_shape_cat(n)`. Its value is the
original geometric level. Its complete map compares with the old fixed
oplax postcomposition functor. Identity/composition use existing strict
functor laws.

Face coefficients are the existing whole shape-reindexing transformations,
using the original geometric shape map, tensor bracketing and word reversal.
Their components compare with the original restriction functors; naturality
is then derived on the complete Cart(A,B) parameter category. This slice
adds no new formal rewrite rule, structural constructor or inverse law.

## Qualification and next construction

The combined inverse packages check before the new geometric coefficient
operations. The 389-input scope passes in 806.969s / 1,348,384 KiB
(receipt `20261114T034604Z-4b122069d2e34266843cf846d9de88de`). The current-parent
import takes 739.39s and the cubical-reference extension takes 55.86s.
It uses 1200s/2GiB, preserving subject reduction,
warnings, serial execution, file limits and no-swap containment. The earlier
cubical selected scope used a 4GiB cap but measured 1,639,600 KiB RSS; this
combined run succeeds at the current 2GiB cap. All 278 current-parent inputs
and the retained higher-data normal form Ω are unchanged. The imported
inverse package, complete index-Hom comparisons and raw-profile controls
pass with the three current shared-source versions; no old source is restored.

The warning inventory is 3,018 critical-pair reports / 181 replaceable
patterns, with no parser issues. All current-parent reports remain. The 49
additional reports belong to imported cubical owners: 41 occurred there in
the earlier scope, while eight profile-admission reports involve identity
presentations loaded earlier in the combined context. The
[warning review](warning_review.json) records their typed-domain and consumer
boundaries without claiming confluence. The new geometric definitions add
no rewrite rule or structural constant.

The next coefficient comparison should follow the existing walking
factorization. The generic left-curry coefficient would have type

```text
G_I(C) = Functor_oplax_cat(I,C)
L_(I,B) : StrictTransfor Cat_cart Cat_cart
            G_(GrayTensor_R(I,B)) (G_B ∘ G_I)
L_(I,B)[C] = nerve_left_curry_func(I,B,C).
```

That is a proposed coherent internalization of the selected biclosed core,
not a result inferred from fixed-C components. Together with the existing
whole walking observer, literal walking iteration and shift, it would support
Nat recursion for the original geometric-to-native decoder. Its reference
components and parameter action must be qualified before claiming the whole
cubical coefficient comparison. No such closure-coefficient owner is added
in the present scope.

Whole cubical coefficient comparison, remaining raw-action diagnostics,
required degeneracies and production/frontend integration remain open.

The [verification record](verification.json) pins both source assemblies,
the reviewed precedence choices, imported inputs and checker. Replay:

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/geometric_coefficients/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/geometric_coefficients/replay.py
```
