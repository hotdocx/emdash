# Fixed-postcomposition intrinsic extraction

Date: 2026-10-30
Status: isolated generic computation and coupled native consumers qualified; native reconstruction remains open
Owner: [native implementation outline](../../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact owner insertions, inputs and receipts](../verification.json)
Parent: [actual native higher-Hom action](../README.md)

Continuation: [Cartesian duality projections and recovered normality](../duality_projection/README.md).
This report retains the preceding source snapshot and its then-current boundary.

## Whole construction and computation

For strict functors F,G:K→B, an ordinary lax ε:F⇒G and H:B→Cat_cart,
fixed postcomposition gives H⋆ε:HF⇒HG. The original extracted cell is

```text
λ_ε(p) : G[p] ∘ ε[x] ⇒ ε[y] ∘ F[p].
```

The [defined producer](postcomp_owner.lpfragment) applies H's existing Hom
action to this cell. The result is a strict transformation inside H's
Cartesian coefficient Hom, whose component at u has the required displayed
comparison type. Nothing makes ε strictly natural across K, introduces an
independent laxity witness, or admits two varying legs to strict Cartesian
composition.

The candidate adds computation at the existing whole extraction owner and
its cell projection:

```text
functord_laxity_transf(H⋆ε,p) = ordinary_view(H₂(λ_ε(p)))
fdapp1_int_cell(H⋆ε,p,u) = H₂(λ_ε(p))[u].
```

These are new structural projection computations for the actual fixed
postcomposition constructor. The parent no-rule comparison failed; they
are not claimed as theorems already following from the old rewrite system.
The whole rule recognizes the actual intrinsic modification. Its fixed
identity keeps the functor-category tag needed for subject reduction.

Three surrounding interactions are explicit:

- [Strict composition](cart_comp_projection.lpfragment) gets its existing
  instance after Cat_cart composition has normalized to Cat_cat.
- [Postcomposition](cart_postcomp_view.lpfragment) and
  [conventional pre/right action](cart_pre_action_view.lpfragment) receive
  the corresponding proof-time views at that normalized category head.
  All actual maps and endpoints remain constrained; post/left naturality
  is not made strict.
- [Ordinary versus displayed extraction](displayed_naturality_view.lpfragment)
  identifies the two whole readings of a Cat_cart-valued transformation's
  actual naturality cell. This closes the H=id overlap.

These endpoint repairs arise from the existing Cat_cart-to-Cat_cat
composition normalization. Its need for specialized instances of generic
laws is a later representation-review item; this tranche preserves that
representation rather than redesigning the coefficient interface.

The [next projection](postcomp_higher_projection.lpfragment) retains the
whole source-fibre arrow action. Its already-capped agreement is
[derived](capped_derived.lpfragment) by staging the generic projection law
and applying the whole functor comparison. No extra rewrite on the expanded
capped expression is added. These proof terms are verification results,
not arguments carried by the operational maps.

## Qualification and remaining boundary

The focused **43-input** scope passes in **50.593s / 224,220 KiB**, receipt
`20261030T013202Z-eddf93c3a320449ba88e16a12a738d98`. It covers whole/capped
extraction, the identity transfor, H=id, whole source-fibre action, derived
capped agreement, a common-carrier negative control, and the actual native
boundary/noncollapse observations.

The coupled **156-input** scope, including both recursive simplex directions
and their higher-cell consumers, passes in **125.653s / 1,460,972 KiB**,
receipt `20261030T013419Z-3bfdf0b9093e47ca9e11c3d9e3d6a00d`. Subject reduction
remains enabled. The core inferred-slot audit reports no unreviewed candidate.

Both scopes add exactly two critical-pair reports, involving the new
coefficient-composition instance and Product_cat_coeff_fapp0_func. The
[typed representative](overlap_controls.lpfragment) joins using the later
existing product-map composition rule. All inherited warning heads and rule
families are retained; there are no new replaceable-pattern or parser reports.
This does not qualify global confluence.

The whole native restriction equality and second walking inverse remain
separate. The first actual tail replay after the postcomposition rule failed
later, at evaluation of the Cartesian total-duality image of the retained
comparison. No rule asserts a native inverse. The final-candidate replay also fails that tail equality (53.526s, receipt
`20261030T014012Z-e468687dd6e647ae9e3827852f6b0e5a`). Its residual is the
component of that same Cartesian total-duality image, with the original θ
retained. Next qualify the existing Cartesian duality mapping action's
component projections and revisit the whole native comparison. The generic
extraction result is not reconstruction.

## Replay and source boundary

From the repository root:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode postcomp-qualified
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode postcomp-integration --assemble-only
```

The first mode uses 180s/2GiB. The coupled integration uses the already
measured 300s/2GiB native allowance. Serialization, file limits and no swap
are unchanged. Exact per-owner hashes and insertion anchors are checked
before replay. Earlier failures have separate modes for the missing
coefficient-composition cut, identity view, endpoint views and higher
projection; none is relabelled as a pass.

This remains a non-library audit candidate. Production sources, main,
frontend source pins and foundational defaults are unchanged. The wider
native inverse/index/coherence and production-promotion obligations remain.
