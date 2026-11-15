# Represented-frame views and the native endpoint

Status: coupled-qualified whole/frame/family views and actual native endpoint
comparison. The original higher-cell
reconstruction remains open. These are non-library audit sources.
Parent: [native precomposition assembly](../native_precomposition_assembly/README.md).

## What changes

Two proof-time comparisons are inserted at their existing owners in a full
copied core. Neither changes runtime reduction or adds a primitive.

The represented-frame comparison exposes the already-derived whole square

```
O(B_F,x) ∘ N_F(x,y;k,v) ≐ N_id(x,y;F[k],v).
```

O denotes total duality. B is the original Sigma base-change functor and N
is the actual negative represented frame. The source evaluator, base functor,
point, arrow, Cartesian inclusion, duality map and Sigma Hom action are all
retained. Ordinary composition handles common reindexing. The independent
derivation predates this view; the [pattern review](REVIEW.md) records its
profile and residual conditions.

The family comparison exposes the independently proved reassociation

```
hom_(F∘G,w) ≐ (hom_id(w) ∘ F) ∘ G.
```

The existing two-factor reindexing view does not handle this normalized
three-factor presentation directly. The new comparison retains the ordered
maps and represented point, and leaves `hom_` stable at runtime. It is placed
beside the existing represented-family reindexing comparison.

## Actual consumer

The preceding assembly already proves the native precomposition-image and
mapped-tail equations. The whole frame equality could not be substituted by
an ordinary proof rewrite inside dependent precomposition: that rewrite's
motive had an arbitrary functor while its tail and result carrier still used
the original endpoint types.

With these views the intermediate expression compares directly with the
original target. Composing it with the retained image proof establishes

```
H[t] ≐ Z.
```

This is the exact original endpoint equation. No transported operational
value or equality-proof argument is introduced. The local 90-input scope
passes in **383.519s / 975,084 KiB**, receipt
`20261115T074349Z-0b57372532d5460bb842bb1d3b99c6a2`.

## Correct validation mode

Bare `assert … ≡ …` checks runtime equality of values, after checking their
types. The initial identity/family failures used that mode and were
misclassified as proof-time obstructions. The initial bare negative checks
also did not qualify these unification rules. Those interpretations are
withdrawn; the earlier sources and execution records are retained as
authoring evidence.

The corrected controls use explicitly typed `eq_refl` assertions and typed
negations. They check the identity specialization and reject changed
reindexing, evaluator arrows, Sigma action, family map and represented point.
The typed native changed-filler control also completes successfully in the
raw-consumer run. The two generic whole runtime normal forms remain
byte-identical to the baseline. [The checker-source record](assertion_review.json)
and the clarified nested SOP distinguish these two kinds of evidence.

## Remaining reconstruction

The unchanged original `native_current_graph_tail_path` still fails when it
asks reflexivity to identify the final composite with the original higher
filler. The raw run reaches that exact equation after the typed native
noncollapse control. The next step is to combine the established endpoint,
mapped-unit and Sigma-action proofs explicitly. Do not replace this
independent readback by a supplied native-arrow eta contract, and do not
report that the full higher reconstruction or native index qualification is
complete. Degeneracies and production/frontend integration remain open.

## Qualification and resources

The local warning categories, mapped source locations, term heads and rule
families match the parent: 2,219 critical-pair reports and 178 pattern reports,
with no parser issues. [The local review](local_warning_review.json) is not a
confluence or production-promotion claim.

The first 180- and 450-second attempts timed out during common-core import.
The same candidate core had completed the generic check earlier. Matched
unchanged owners before the inserted frame view also became slower; the
cause of the timing variation remains unresolved. Explicit per-target time
headroom was increased while preserving the 2-GiB cap, GC settings, subject
reduction, serial execution, no swap and the 64-MiB file cap. Defaults,
tooling and the resource SOP were not changed to accommodate the variation.

The combined gate retains all 518 previous inputs and changes only the
copied core among them. Its 540-input source inventory is pinned in
`coupled_inputs.json`. The gate passes in **1065.719s / 1,488,172 KiB**, receipt
`20261115T081255Z-c252fe8e6cb648e883515b322797cae3`. Every earlier input is
retained, with only the copied core changed. All six original normal forms
are retained. Warning categories, mapped locations, term heads and rule
families match: 3,074 critical-pair and 181 pattern reports, with no parser
issues. [The coupled review](coupled_review.json) records that boundary.
This is not a global confluence or production-promotion claim.

Replay the exact source snapshots with `python3 replay.py --assemble-only`,
or omit that flag for the bounded coupled run. `--mode local` selects the
90-input local qualification. The `before`, `frame-only-native-failure` and
`raw` modes preserve their recorded failed boundaries. The frame-only mode's
bare controls are historical diagnostic material, not proof-time guard
qualification. `python3 build_view.py` verifies the emitted core clause.
