# Identity-image source review

Status: qualified non-library whole evaluation comparison and native unit proofs;
no production promotion, 2026-11-14.
Parent: [qualified identity inclusion](../classified_identity_projection/README.md).

## Selected construction and boundary

The selected candidate adds one whole proof-time evaluation coherence:
evaluating the represented postcomposition telescope at u agrees with
precomposition by u after the actual Hom action of F. This is explicit core
coherence, not a whole equality inferred from component observations. Both
runtime owners remain unchanged, and the rule retains F, u and the entire
compared composite.

The independent pre-existing higher actions agree before this comparison.
Its local whole/higher and changed-input/nonconversion controls pass. The
exact transport functors found inside native reconstruction also agree in a
separate whole-functor proof. The shared-reference form is included in the
combined qualification, rather than borrowing the older duplicate-body run.

The experimental global identity-image, composition-absorption and
identity-value hints are **unselected**. Their local successes did not close
the native theorem. Some proof attempts incorrectly requested D = O(D), which
was not admitted. Those modes preserve the experiments and their exact limits.

## Derived unit proofs

Exact inspection shows that the residual identity image has identical source
and target objects. Its source is a total-dual Sigma whose family differs
from the identity's Sigma family only in one whole transport functor. The
image's codomain is also the total dual of the surrounding composition category.

The checked proof proceeds through existing owners:

1. Compare the identities of the two Sigma-family presentations, at an
   arbitrary total object.
2. Map that comparison through the **whole Hom action** of the given functor.
3. Compose with the existing strict-functor unit proof `fapp1_id_path`.
4. Specialize to the actual `sigma_pullback_total_func` Hom and then to the
   native walking-arrow target functor.

The capped-action spelling failed because source-classifier inference tried
to equate a category with its total dual. Applying `fapp0` to the already typed
`fapp1_func` succeeds and still projects to the original capped action. No
identity discriminator is weakened, and no equality proof is added to an
operational constructor.

| Consumer | Result |
| --- | --- |
| Staged unit with a dual target | Pass; revalidated in 104.691s |
| Identity comparison in the two Sigma presentations | Pass; 287.846s |
| Image under an arbitrary functor from the total-dual source | Pass; 106.202s |
| Actual generic Sigma pullback Hom | Pass; 143.857s |
| Native walking-arrow specialization, arbitrary source-total object | Pass; 213.860s / 1,022,788 KiB |

These prove the relevant unit comparison, **not the complete raw native
reconstruction theorem**. The original theorem still has a later identity
transformation action with a repeated-target annotation mismatch. The exact
first differing expression is recorded in `remaining_identity_transfor.json`;
that inspection alone does not authorize a new computation rule.

## Evidence and replay

`verification.json` pins the selected and unselected source stages, programs,
receipts, resource limits and expected outcomes. `replay.py --assemble-only`
reconstructs the complete selected scope; omit `--assemble-only` for its
bounded check. `--mode native-unit` selects the focused native consumer.

The combined **482-input** scope passes with subject reduction in **606.481s /
1,388,120 KiB**, using the measured 1200s/2GiB profile. Receipt:
`20261114T173647Z-84a98551cb3546479b88d79c82bb7e2e`. It retains every one of
its 440 parent inputs, changing only the copied core, and preserves the
original Ω observation. Warning categories, families and source locations
(after the 21-line insertion map) are unchanged: 3,012 critical-pair reports
and 181 pattern reports, with no parser issues. The inferred-slot audit remains
0 unreviewed / 80 explicitly retained cases. This is not a confluence claim.

The new unit proof commands remain below the 0.5-second timing threshold;
their measured run totals are dominated by imports. The larger coupled scope
and different execution times are recorded without attributing their variation
to host load or claiming a performance benchmark. No production, registry,
frontend or full-library gate is claimed by this audit.

`inspect.py` reproduces `explicit_arguments.json` from the retained explicit
normal form. `inspect.py --identity-transfor` reproduces the later annotation
inspection. `--log PATH` accepts an independently replayed log.
`build_actual_comparison.py` regenerates the exact proof-only transport
comparison. Large explicit normal forms remain ignored execution artifacts.

A launch PATH typo once selected the host checker. Its guarded allocation
failure is excluded from mathematical and performance qualification. A later
pullback proof had an incorrect explicit/implicit endpoint application; the
corrected proof passes. Neither authoring error changed resource policy or
formal computation. The replayer verifies the pinned checker hash.
