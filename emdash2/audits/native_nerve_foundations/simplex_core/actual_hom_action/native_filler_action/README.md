# Native higher filler with fixed side arrows

Date: 2026-11-06
Status: whole reference qualified; higher reconstruction equality still open
Owner: [computational reassessment](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md)
Runtime: selected [capped total-duality audit](../total_duality_review/README.md), unchanged
Evidence: [exact inputs and receipts](verification.json)

## Construction and purpose

For q=(x,y,u), r=(x′,y′,v), fixed a:x→x′ and b:y→y′, define

```text
H = Hom_(Hom_C(x,y′))(b∘u, v∘a)
J : H → Hom_N(C)(q,r)
J[α] = (a,(b,α)).
```

The [inclusion](inclusion.lpfragment) is a defined composite of two existing
Sigma-Hom fibre inclusions. Its intermediate category is the actual
PathOut Hom; total duality reads the outer inclusion in the native direction.
No substitute Hom category, primitive, rewrite/unification rule or supplied
comparison is introduced. This construction does not assume reconstruction.

Let G be the existing native reconstruction functor. The [reference](reference.lpfragment)
defines G₁∘J with its actual source and target. The checked observations are:

- J[α] computes to the original native square (a,(b,α));
- the first boundary of J[Θ] is id_a for an arbitrary higher filler Θ:α→β;
- computation does not identify J's images of independent Θ and Θ′;
- (G₁∘J)[α] computes to the same original native square.

The two [higher images](higher_images.lpfragment) separately typecheck in
the same actual category

```text
Hom_(Hom_N(C)(q,r))(J[α], J[β]).
```

Their [proof-time equality](higher_pending.lpfragment) remains unproved:

```text
(G₁∘J)[Θ] ≐ J[Θ].
```

This is a derived-output obligation, with no operational proof argument.
The typed failure isolates the reconstruction problem even when both side
arrows are fixed. It is not a counterexample to the mathematical equality,
and the successful object/typing/noncollapse checks are not an inverse.
The original moving-boundary consumer remains a separate required gate.

## Ownership and discarded annotation

The failed proof retains the existing intrinsic index transformation
`fdapp1_int_presheaf_arrow(tapp1_at_transf(ε_native,q),…)` inside the
higher-action pipeline. A later extraction acts on a postcomposition of that
index transformation. The scalar native filler rule is not a specification
of its whole changing-index action. Trace or construct that action at the
existing owner, using the actual Sigma structure; do not add the reconstruction
equation or a point-Θ shortcut as a rule. An unreduced occurrence in a printed
residual alone does not establish that a generic rule is missing.

The [simpler tail annotation](simplified_tail_pending.lpfragment) fails
earlier, when typing the first tail as a plain PathOut Hom. Its expanded
endpoint retains transport along an erased-source identity. The actual
native Hom reference avoids that presentation change, so repairing this
annotation is not a prerequisite for the higher comparison.

## Qualification and replay

The reference passes **35 inputs in 96.208s / 380,888 KiB**, subject reduction
enabled, receipt `20261106T062942Z-c89fd96320474129a2e43af56344fd5a`.
Its existing native-action import takes 95.72s; the new reference declarations
are not the dominant cost. The typed higher equation fails in 120.129s,
receipt `20261106T063144Z-dcecd6e867314320aafba7b63231d967`.
The simpler annotation fails in 75.286s,
receipt `20261106T061658Z-bb3ec55b583740dc8d3e31fd0faf3e93`.

All three scopes have identical warning categories, locations, term heads
and rule families: 2,150 critical-pair reports, 178 replaceable patterns and
no parser issues. These are inherited diagnostics, not confluence evidence.
Production sources and the selected audit runtime are unchanged; their
broader qualification is carried forward, without another aggregate.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/native_filler_action/replay.py --mode reference --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/native_filler_action/replay.py --mode reference
```

Modes `higher-pending` and `simplified-tail-pending` preserve actual checker
failures. They are not green gates. Each replay verifies the selected parent,
artifacts and complete target dependency hashes before running the pinned
checker through the existing serial guard. The inherited 180s/2GiB profile
keeps the 64MiB file limit, no-swap containment and explicit GC settings.
No full native normal-form expansion was attempted.
