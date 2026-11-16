# Native Sigma-Hom admission diagnostic

Date: 2026-11-16
Status: diagnostic only; no new core rule or completed reconstruction
Parent: [duality stability](../native_duality_stability/README.md), `represented` mode
Owner: [native adaptation plan](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

The parent restores ordinary duality/postwhiskering heads and passes its
83-input focused qualification. Its 605-input coupled run allocation-fails
at `native_sigma_actual_hom_path`, at both 2 GiB and 3 GiB. This audit separates
formation of that theorem's type from checking its proof. It changes only
the temporary diagnostic `native_sigma_context_native.lp`; the candidate core
and its imported construction interfaces are unchanged.

## Question and result

Write `F = sigma_map_func(FF)`. The original specialization asks the reference
whole map to inhabit

```text
Functor(Hom_ΣE(s₀,t₀), Hom_ΣD(F[s₀],F[t₀])).
```

The reference declaration instead uses `s₁ = native_sigma_context_source`
and `t₁ = native_frame_precomp_value`. The original endpoints are the native
source and native endpoint. These are two presentations within the same
construction; the diagnostic must establish their required type conversion,
not replace the original varying higher cell or carry equality arguments in
an operational constructor.

The reference map checks in its own declared carrier. Admitting it at the
original carrier allocation-fails even without an equality theorem or proof
body. This localizes a resource failure; it does **not** establish a typing
contradiction, nor that additional memory can never help.

| Mode | Isolated observation | Recorded outcome at 2 GiB |
| --- | --- | --- |
| `statement` | Form the original equality type without a proof | Allocation failure, 185.521s |
| `right` | Admit the reference map at the original Functor carrier, without equality | Allocation failure, 192.525s |
| `inferred` | Infer the reference map at its declared carrier | Pass, 238.786s |
| `carriers` | Separate category-equality observations using inferred reflexivity | Pass, 253.012s; qualification below |
| `printed` | Infer a named reference map and print its type | Pass, 247.192s; retains the reference endpoints |
| `functor-views` | Convert one Functor argument at a time using a variable map | Allocation failure at the source view, 287.704s; target view unreached |
| `generic-views` | Make the unrelated Functor argument a fresh category variable | Allocation failure at the source view, 296.142s; target view unreached |
| `explicit-anchors` | Spell out reflexivity at the original category | Allocation failure at the source observation, 281.140s; target unreached |
| `reference-anchors` | Print the inferred proofs and spell out reference-category reflexivity | Print succeeds; source observation allocation-fails, 304.294s; target unreached |

These modes use 450 seconds, 2 GiB, a 64 MiB output cap, warnings, subject
reduction, serial execution, `OCAMLRUNPARAM=o=20,v=1024`, and no-swap
containment. Exact source/dependency hashes, receipts, runtime settings and
RSS measurements are in [verification.json](verification.json).

The `right-4g` control uses exactly the same 82 inputs and checker as `right`,
with only the memory cap raised to 4 GiB. It also allocation-fails, after
332.617s with 3,915,056 KiB peak child RSS. Available host memory before the
run was 17,787,948 KiB. The deadline, GC settings, subject reduction and
no-swap containment were retained. No cap above 4 GiB was tested for this
isolated target; the result does not rule out success at a higher cap.

All ten executions retain 2,246 critical-pair reports and five replaceable-
pattern reports from the unchanged imported construction. The extra useless
let-binding warnings belong to these diagnostics. Matching counts are not a
confluence certificate.

The inferred carrier proofs print as reflexivity at the **reference**
categories, not the original categories. They are insufficient as the SOP's
explicit-carrier conversion qualification: spelling out the reference anchor
also allocation-fails. In addition, equality at `Obj Cat_cat` is interpreted
through `OmegaEquiv`; a category-equality observation must not be substituted
for the actual decoded Functor admission. No result here closes the original
whole theorem, graph reconstruction or the coupled qualification gate.

The generic-target control rejects the proposed explanation that a large
common product codomain alone causes the source conversion failure. It does
not identify the exact expensive reduction or justify changing the generic
Functor/Product interfaces. Earlier proof-opacity, image-hint-removal and
runtime-equal compact-definition trials remain recorded in the parent audit.

## Replay and continuation

```bash
python3 emdash2/audits/native_nerve_foundations/native_sigma_statement/replay.py --mode inferred --assemble-only
python3 emdash2/audits/native_nerve_foundations/native_sigma_statement/replay.py --mode right
```

Assembly replays uniquely guarded edits over the pinned parent and verifies
the exact inputs of the recorded check. A failure mode deliberately retains
the checker's nonzero exit status. Do not use it as a passing mathematical
test. Mutable execution packages and logs remain ignored; these small source
fragments and receipts preserve the diagnostic boundary.

The measured 4 GiB retry does not resolve admission. Next isolate inference of the explicit
Hom carrier from its conversion, using the printed reference term rather than
adding further structural contracts on the basis of an allocation failure.
The operational interfaces remain proof-free. Reconstruction, required nerve
degeneracies and production/frontend integration remain open.
