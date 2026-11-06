# Higher-image typing and structural-interface review

Date: 2026-11-06
Status: checked references and open comparison; no new selected runtime rules
Parent runtime: [constant-target composition action](../constant_section_action/README.md), checkpoint `5cc7ce9c`
Decision: [structural-interface review](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md#structural-interface-review)
Evidence: [source pins and receipts](verification.json)

## What is established

The two [negative first-Hom maps](maps.lpfragment) are the actual total-duals
of the cone graph's and fixed-source inclusion's Hom maps. Their source is
the existing negative Sigma-Hom total; it has not been replaced by a proxy.
For arbitrary A and Ω in that source, the two [higher images](images.lpfragment)
typecheck independently at their own endpoints. This 32-input scope passes
in 125.099s, receipt `20261106T182739Z-e6959313c8ff4b8b9d74be5f492b25f1`.

The [typed comparison](comparison_pending.lpfragment) first proves agreement
on the negative-Hom objects. Its subsequent higher-image equality still
fails, receipt `20261106T183011Z-3b69dd6e294c431eabee895ebbba71d1`, 127.162s.
The failed comparison now has one value obligation; the earlier additional
endpoint-presentation obligations are absent. Independent typing is not an
inverse theorem, and this failed process is not reported as passing.

The [whole fixed-postcomposition Hom reference](postcomposition_reference.lpfragment)
also typechecks on the unchanged selected runtime, receipt
`20261106T183938Z-91cea369f2df4d6887fc2604540ebf7a`, 97.214s. It uses the
existing extracted naturality cell, the actual fibre Hom functor and ordinary
precomposition. No new comparison cell, inverse or operational equality is
an argument. This is a typed candidate body, not a proof that the current
intrinsic owner already computes to it.

## Unselected investigation and interpretation

Trial projections for total-duality coefficient postcomposition, two reused
total-precomposition units and inference changes in identity annotations
advanced the printed comparison but did not prove the higher equation.
The whole/capped transported-identity, normality, identity-transformation and
changed-filler controls checked in prefixes before the later comparison
failure. No coupled integration gate was run for that candidate, and it is
not selected. The ordinary identity-functor tag trial did not advance the
consumer and was reverted from the owned temporary copy.

The source-snapshot receipts identify those trials. Printed failed goals are
not completed normal forms. In particular, the raw identity-view assertion
also distinguished alternate stored functor presentations; its failure was
not, by itself, a proof that identity computation failed. A separate small
normal-form query exposed an actual identity. No full native graph
normalization was attempted.

The source-pinned parent remains the selected implementation. The working
`simplex-core-9v_j4x4e` scratch package contains unselected experiments and
must not be used as the continuation baseline. Start with the parent replay.
The next task is the primitive/universal-interface review requested by the
user, rather than another sequence of local normalization patches.

## Replay

These modes add only the checked reference programs to the selected parent;
there are no runtime owner edits. The pending comparison preserves exit 1.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/higher_image_review/replay.py --mode images --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/higher_image_review/replay.py --mode images
```

The `comparison-pending` and `postcomposition-reference` modes retain their
own exact input snapshots. Subject reduction, serial execution, 180s/2GiB,
64 MiB file limits, no swap and explicit GC settings are unchanged.
