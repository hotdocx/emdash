# Represented-frame target reduction

The current target-readback failure is one explicit equation. Write O for
total duality, h for the original moving cell, and J for the actual source
projection on its index. Its required value is J[h] = A. The remaining
negative represented frame is

```
N : O(Hom_C(x,x₂)) → O(Σ_C Hom_C(x,−))
N[a] = (y₂, v ∘ a).

Z = precomp_(N ∘ J)(h, (b,α))
  ≐ (b, (v ⋅ A) ∘ α).
```

The right-hand pair is now obtained by the checked intrinsic fibre-image
proof and the existing whole Sigma-Hom fibre inclusion/base-change map.
It is not a replacement definition of Z.

The next bounded route is:

1. Use `native_precomp_composite_path` to expose J[h], and the existing
   Sigma projection to identify it with A. Keep the actual maps and points.
2. Compute the next Hom of N through the represented-frame construction.
   `native_sigma_eval_higher_view` now compares the next Hom of the whole
   Sigma evaluator with the fibre evaluator. The analogous whole Hom
   component comparison is already `nerve_hom_int_component_path`.
   Investigate the same typed-identity/strict-naturality technique for its
   next Hom, rather than postulating a new Sigma action.
3. At the fixed fibre object v, that action should be the vertical Sigma
   arrow whose fibre is v ⋅ A. In the total opposite it has the reversed
   direction. Inspect the existing ordinary Hom component projections
   before choosing an additional computation clause.
4. Apply the mapped-arrow precomposition comparison at fixed endpoints,
   then the existing Sigma composition beta on the two actual constructor
   arrows. This should produce (b,(v ⋅ A) ∘ α).

Do not retry ordinary rewriting of a whole functor inside dependent
precomposition while keeping its old fixed endpoints; that motive failed
in the earlier assembly. Compare its actual arrow image instead. Do not
infer equality of whole functors from their object observations.

The source image, comparison with the pinned raw right factor, the original
moving-cell readback and whole negative-index action still require their
own qualification. The present target equation does not close those tasks.
The earlier 4-GiB native pair-evaluation profile remains separate; these
new generic/native fibre-image checks passed under 2 GiB.

Use the replay's qualified copied core (`966ab76d…`) when inspecting
projection-order behavior. It includes earlier audited identity-action
repairs that are not yet promoted to the production file.
