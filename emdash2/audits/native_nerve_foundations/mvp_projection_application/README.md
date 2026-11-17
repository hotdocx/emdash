# Product projection and composition application

Date: 2026-11-17 UTC
Status: object comparison clears; composite-source curry comparison remains in counit proof
Parent: [qualified comma/section corrections](../mvp_comma_rule_interaction/README.md)
Plan: [MVP promotion](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md)
Evidence: [exact receipts and inputs](verification.json)

The corrected core checks the complete comma owner and the full nerve MVP.
Its remaining existing-library gate is an object-action comparison inside
`one_cat_hom_comparison_unit_component_path`. The term has projected a
product-valued composite functor before applying it. Its expected endpoint
uses application before projection.

The candidate view records the ordinary product-component compatibility:

```text
(π₂(G ∘ F))[x] ≐ (π₂G)[F[x]].
```

It retains the projected whole functor's runtime head and all actual data.
The comparison removes one composition from under the projection. It adds
no runtime rewrite, public symbol, operational equality-proof parameter, unit
or counit law. The literal product target identifies the functor-component
projection; this is not a projection rule for arbitrary dependent totals.

## Evidence and limitations

The initial attempt to prove this comparison through `eq_ap` before installing
the view fails at the same comparison. **Do not cite that attempt as an
independent derivation.** The proposed view is an explicit implementation
comparison for product action and composition.

Two exploratory assertions also guessed the wrong runtime form for a direct
or staged object-projection expression. They failed and remain unselected.
The explicitly typed probe instead measures both normal forms:

```text
projection of the composite, then application:
  λ X Y A B G F x, fapp0 (sigma_Snd (comp_fapp0 G F)) x

staged object projection of application:
  λ X Y A B G F x, fapp0 (sigma_Snd G) (fapp0 F x)
```

That probe passes in **168.470s / 475,424 KiB at 180s/2GiB**, receipt
`20261117T063157Z-63f18415a0434a838ea63a69549744f5`. Its typed reflexivity
comparison succeeds; runtime conversion remains negative, and a comparison
which changes the actual input functor is rejected.

The original Hom-comparison module passes its unit-component proof with this
view, then reaches the counit-component proof. Its expected target has reduced
to the bare object `x`, while the first view only matches application-shaped
targets. Operational definitions and proofs are unchanged; the unsuccessful
proof reordering from the parent audit is not selected. A control now compares
against an arbitrary object, retaining the same computed-object condition.
It uses a real Sigma diagonal built from the identity functor and a terminal
section, and checks that a different object is not identified. This control
passes in **121.079s / 478,288 KiB at 180s/2GiB**, receipt
`20261117T070712Z-be727e9479994f39bb9bb1859a89aa40`. Its runtime normal form
still retains the projected composite. The general target is constrained to
the same computed object; it is not an unconstrained equality conclusion.
Production remains unchanged. The central results below concern this version;
the 273-input MVP still needs replay on this newer core.

The 900-second central run completed 105 dependency modules without reporting
a typing failure, then timed out during a later import. The first large
import command accounted for 811.27s. An exact-input retry used 1,500 seconds
with the same 4GiB/no-swap/serial bounds; defaults are unchanged. This is
cumulative validation headroom, not a performance qualification. Preserve the
timeout as such. Its receipt child-RSS field does not measure the scoped
checker's peak; a live sample was 1,310,604 KiB at elapsed 10m21s.

The exact 1,500s retry finishes in **840.982s / 2,535,064 KiB** without a
resource failure. The former object comparison is cleared. The counit proof
now reaches a whole represented-curry comparison after its composite source
functor has expanded into two opposite factors. The existing generic component
lemma is being staged before unit/counit specialization on this corrected core;
its earlier attempt was blocked before this point by the object comparison.
No operational definition, public statement or rule in that library module
changes in the staging candidate.

## Replay

From the Git root:

```bash
python3 emdash2/audits/native_nerve_foundations/mvp_projection_application/prepare.py --mode explicit
```

Preparation verifies exact source hashes and emits an ignored package. It does
not run Lambdapi. Use the existing guarded runner, pinned checker and settings
in the receipt. Preserve subject reduction, serial/no-swap containment and
the measured per-target resource bounds.

| Mode | Boundary |
| --- | --- |
| `path-before-view` | Unsuccessful attempted proof before the view. |
| `implicit-direct` | Unsuccessful runtime-route assertion. |
| `implicit-staged` | Unsuccessful staged-route assertion. |
| `explicit` | Typed comparison, runtime boundary and retained input data pass. |
| `consumer` | Original unit proof checks; counit's variable endpoint remains unresolved. |
| `object-target` | Same conditional view with arbitrary comparison target; Sigma diagonal, distinct-object and inherited controls pass. |
| `mvp` | Full 273-input nerve interaction scope; pending on this core. |
| `central` | Complete central production diagnostic; pending on this core. |
| `consumer-object` | Original Hom-comparison owner with general object-target view; pending. |
| `mvp-object` | Full nerve interaction scope with general object-target view; pending. |
| `central-object` | 900s timeout; 1,500s retry reaches a finite composite-source curry comparison in the counit proof. |
| `proof-stage-object` | Existing generic component lemma staged on the corrected core; direct owner check pending. |
| `proof-stage-central` | The same staging in the full central diagnostic; pending. |

Replay after changing the projection/application owners, this view, or its
actual consumer. Production acceptance requires the actual consumer and full
MVP scopes on the selected core, not only the small observer.
