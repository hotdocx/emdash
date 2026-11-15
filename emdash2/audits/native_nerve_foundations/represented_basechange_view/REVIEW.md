# Review of the represented-frame comparison

Status: coupled-qualified proof-time views with typed local/native controls.
The original higher reconstruction and production promotion remain open.

The independent mathematical source is
`native_precomp_total_frame_path`, checked before this view in the
[precomposition assembly](../native_precomposition_assembly/README.md).
For total duality O, it compares O(B_F,x) ∘ N_F with N_id at the actual image
F[k] and retained v. Its derivation uses the existing strict Cartesian
base-change transformation, whole Hom naturality, evaluation and duality.
The view does not supply that derivation or a new inverse law.

## Pattern and retained data

The checker normalizes composition to the left-associated word

```
O(B_F,x) · R(evaluation_(k,v)) · R(inclusion) · R(op-map)
         · O(Sigma-Hom) · O(represented-Hom-action_F).
```

The target is the corresponding five-factor identity-family word. A common
reindexing is handled by existing composition comparison, so the rule is on
the bare frame rather than a native-context or index-word special case.

The residual constraints retain:

- the actual base functor F, matching it against the represented Hom action;
- both bases, represented endpoints x,y, point k and arrow v;
- the represented target family `hom_id(x)`;
- the total-dual index, source Cartesian Hom category, target Cartesian Hom
  category and output total;
- the actual Cartesian inclusion, duality map and Sigma Hom action; and
- the complete target evaluator prefix at F[k],v.

The target prefix is not discarded. No injectivity of F or of a duality
alias is used to recover parameters from F[k]. The point is recovered from
the source evaluator. An arbitrary Sigma action or prefix must still satisfy
the complete residual comparison. The profile remains the admitted Cartesian
coefficient; arbitrary lax displayed-map naturality is not made strict.

The LHS matches stable `CoAbove2_func`/`Op_func` heads, not the reducible
`TotalOp_func` alias. Internal inferred categories are underscores. The outer
categories are retained as variance guards and checked against their actual
whole types. The static LHS scanner reports no compound-slot candidates;
that result does not replace this manual owner/profile review.

## Computational and validation boundary

This is a unification comparison, not a runtime fold. The two explicit whole
normal forms are byte-identical in the before/after generic checks. The view
is inserted in a full source copy beside the existing represented-fibre
comparison, after all required owners and before downstream consumers.

Validation correction: the initial identity and family checks used bare
`assert … ≡ …`, which checks runtime equality of values. Their failures do
not establish an obstruction to proof-time conversion. Likewise, the initial
bare negative assertions did not qualify the new unification rules. The
pinned checker's `src/handle/query.ml` distinguishes these branches: it uses
`Eval.eq_modulo` for the values of a conversion assertion, and the type checker
for a typing assertion. The corrected controls use explicitly typed
`eq_refl` assertions and negations. The corrected identity proof-time control passes. The independent whole identity proof and
the separate unchanged-runtime observations are retained. No broader Sigma
unit rule is introduced to make a runtime assertion pass.

Required local controls retain differing reindexing maps, differing evaluator
arrows and an arbitrary replacement for the Sigma Hom action. The first real
consumer is the original dependent precomposition endpoint, using the actual
native frame and tail. Its proof must avoid substituting an arbitrary
functor into a context whose endpoints still refer to the original functor.
No operational equality-proof argument or cast is introduced.

Coupled qualification must preserve every source in the previous 518-input
scope, allowing only the reviewed copied-core insertion and the new audit
consumers. Warning locations need the corresponding line mapping; counts
alone do not qualify the change. Higher-data observations, the original
maps, strictness profiles and inverse packages must remain intact.

## Reassociated family presentation

The native consumer also needs `hom_(F∘G,w)` to compare with
`(hom_id(w)∘F)∘G` after composition normalization. The independent
`native_recon_hom_reindex_composite_path` predates both views. The added
family clause sits beside the existing two-factor reindexing view and
retains both ordered maps, all bases and w. Typed changed-map and changed-point
controls pass. This does not assume injectivity of F or of composition.
Both views retain all 518 old coupled inputs and their six normal forms.
