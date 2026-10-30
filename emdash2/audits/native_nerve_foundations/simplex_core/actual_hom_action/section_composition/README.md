# Section postcomposition through displayed composition

Date: 2026-10-30
Status: selected in the isolated native audit; production promotion and native reconstruction remain open
Owner: [native implementation outline](../../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact edits, sources, receipts and warnings](../verification.json)
Parent: [Cartesian duality projections](../duality_projection/README.md)

Current continuation: [generic intrinsic vertical composition](../vertical_composition/README.md), based on this qualified section-composition source. The intervening [specialized diagnostic](../dual_composition/README.md) remains unselected.

## Selected implementation

The public section operation retains its name and type, with an actual body:

```text
section_postcomp_sec(FF,s) ≔ comp_catd_fapp0(FF,s).
```

Here s is a displayed map const(1)⇒E and FF is E⇒D. The whole intrinsic
action and index arrow now inherit the existing displayed-composition
ladder. No new intrinsic projection rule, equality argument or supplied
comparison cell is needed. The [six exact edits](edits.json) replace the
declaration, retire its separate identity/associativity/congruence and
component rules, and normalize three existing cubical comparison patterns.
Operational callers can still use the public name; no rule pattern retains
the newly reducible alias.

The [whole intrinsic](intrinsic_root.lpfragment) and [index](index.lpfragment)
consumers pass with neutral u,v:Obj(Terminal_cat), not only Terminal_obj.
The [canonical observations](observations.lpfragment) retain piapp0,
piapp1 and ordinary constant-target evaluation. That last projection is
kept at the actual displayed composite with its semantic coefficient guard.

There is a deliberate representation change: the whole fibre component
retains the actual composite FF[x]∘s[x], rather than forcing the former
Obj_func presentation of its value at Terminal_obj. **Literal whole
terminal-component normal forms and broader library clients still need
review before production.** No global terminal eta has been added. This
evidence supersedes the preceding audit's provisional instruction to preserve
the primitive runtime head; it does not silently promote the alternative.

## Rejected primitive route and retained native observations

The initial whole section/composition comparison failed. Adding both a
Catd comparison and an ordinary-carrier view did not qualify an intrinsic
root rule: subject reduction failed at the expanded Homd endpoint. Removing
that rule and checking an independent typed intrinsic body also failed.
Modes section-before, section-primitive-root-pending,
section-primitive-mirror-pending and section-primitive-body-pending preserve
these failures. Their views and proposed rule are not selected.

The alias initially exposed a missing unit projection on a total-dual source.
The [source-tagged tapp1 unit](total_source_unit.lpfragment) restores the
earlier native square observation. Its [reviewer](qualification.lpfragment)
also rejects replacing an arbitrary loop by the identity. The selected
scope retains whole section/index, wrong-map/section, actual native square
and next-Hom typing/noncollapse checks.

## Evidence and precise remaining boundary

| Scope | Outcome | Receipt |
| --- | --- | --- |
| Whole intrinsic/index action | Pass, 51.358s / 195,756 KiB | `20261030T093917Z-77933965fce24734aebeadd3a38c9a90` |
| Focused qualification, 70 inputs | Pass, 56.111s / 338,672 KiB | `20261030T104851Z-cd5f28ddc1934379b996410f3b8af619` |
| Coupled native scope, 175 inputs | Pass, 149.242s / 1,427,052 KiB | `20261030T105536Z-c2b004cb7fb44e9c8417aad1c6c1c2d7` |
| Higher native tail equation | Fail, 74.687s / 387,108 KiB | `20261030T101131Z-1358fc1c601e4fb5809003ea17733507` |

Subject reduction remained enabled. The coupled warning comparison against
the preceding 166-input scope records 17 net additional critical-pair reports,
181 replaceable patterns unchanged, and no parsing issue. The added families
concern composite evaluation and the source-tagged unit; removed families
include the retired section projections. The manifest maps locations back to
the baseline. Core and cubical strict inferred-slot audits have no unreviewed
candidates. These observations do not establish full confluence or qualify
the changed representation for every library client. The different scope
sizes do not justify a performance-improvement claim.

The higher native tail now reaches intrinsic naturality of a vertical
composite of total-dual transformations at the actual R(Cat_cart) index
coefficient. The [whole dual-composite identity](dual_composite.lpfragment)
checks, but its intrinsic projection is still open. Next test that precise
projection against the native consumer. Do not install a reverse whole
TotalOp composition fold alongside the existing distribution rule.

NativeSigmaRestrictionComparison(C), the second walking inverse and the
remaining simplicial/cubical inverse/index laws remain unproved. This tranche
does not add an inverse rule, operational proof payload or new family profile.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode section-qualified
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode section-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode section-native-pending --assemble-only
```

The focused and coupled scopes retain 180s/2GiB and 300s/2GiB respectively,
with serial execution, file limits and no swap. Replay verifies exact source
hashes before each guarded replacement and verifies the final dependency
closure. The expected-failure modes are evidence, not positive checks.
Production sources, main, book and frontend pins remain unchanged.
