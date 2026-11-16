# Native Sigma-Hom admission diagnostic

Date: 2026-11-16
Status: original-carrier map admission qualified at 6 GiB; no new core rule or completed reconstruction
Parent: [duality stability](../native_duality_stability/README.md), `represented` mode
Owner: [native adaptation plan](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

Priority update, 2026-11-16: this investigation is retained as follow-up to the
[face-indexed production MVP](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md).
Neither public nerve inverse root imports this auxiliary Sigma-Hom diagnostic.
Its failure is not silently converted into a successful production check.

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

The reference map checks in its own declared carrier. Admission at the original
carrier allocation-fails at 2 GiB and 4 GiB, without an equality theorem or proof
body. The subsequent **6 GiB retry passes on exactly the same inputs**.
This is a measured resource boundary, not a typing contradiction. The original
equality theorem, full coupled replay and higher reconstruction are separate.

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
| `carrier-formation` | Form both source categories explicitly, then compare named aliases | Both categories and the unchanged-carrier map check; explicit category comparison allocation-fails, 280.513s; decoded map comparison unreached |
| `endpoint-runtime` | Compare both original/reference endpoints directly by runtime conversion | Both pass, 261.671s / 1,012,792 KiB |

These modes use 450 seconds, 2 GiB, a 64 MiB output cap, warnings, subject
reduction, serial execution, `OCAMLRUNPARAM=o=20,v=1024`, and no-swap
containment. Exact source/dependency hashes, receipts, runtime settings and
RSS measurements are in [verification.json](verification.json).

The `right-4g` control uses exactly the same 82 inputs and checker as `right`,
with only the memory cap raised to 4 GiB. It also allocation-fails, after
332.617s with 3,915,056 KiB peak child RSS. Available host memory before the
run was 17,787,948 KiB. The deadline, GC settings, subject reduction and
no-swap containment were retained.

The user-requested `right-6g` retry passes in **332.619s / 4,370,356 KiB**.
It retains exactly the same 82 inputs, checker, GC settings and warnings.
The cap is 6 GiB, with 18,038,712 KiB available host memory measured before
launch. Its 600-second deadline allowed headroom after the 333-second 4 GiB
failure; actual completion remains below the earlier 450-second deadline.
No normal default or formal source was changed. This qualifies the actual
decoded Functor admission, but not the original equality proof or coupled gate.

The carrier/endpoint diagnostic executions retain 2,246 critical-pair reports
and 182 replaceable-pattern-variable reports from the unchanged imported
construction. The canonical repository parser corrects the earlier count of
five, which counted a different literal message rather than this warning class.
The extra useless
let-binding warnings belong to these diagnostics. Matching counts are not a
confluence certificate.

The inferred carrier proofs print as reflexivity at the **reference**
categories, not the original categories. They are insufficient as the SOP's
explicit-carrier conversion qualification: spelling out the reference anchor
also allocation-fails at the original 2 GiB limit. In addition, equality at `Obj Cat_cat` is interpreted
through `OmegaEquiv`; a category-equality observation must not be substituted
for the actual decoded Functor admission. No result here closes the original
whole theorem, graph reconstruction or the coupled qualification gate.

The generic-target control rejects the proposed explanation that a large
common product codomain alone causes the source conversion failure. It does
not identify the exact expensive reduction or justify changing the generic
Functor/Product interfaces. Earlier proof-opacity, image-hint-removal and
runtime-equal compact-definition trials remain recorded in the parent audit.

The direct endpoint tests strengthen the diagnosis: the two source categories
are well-formed, and their corresponding endpoints are runtime-convertible.
The original allocation failure occurs when comparing the enclosing Hom carriers;
that admission now completes at 6 GiB.
The pinned checker's `Infer.unif` and `Infer.coerce` attempt runtime conversion
before some constraints reach the unifier; `Eval.eq_modulo` ordinarily reduces
applications before comparing their arguments. This is a relevant source-level
lead, not an established allocation profile or a selected checker patch.
No checker change was made.

A separate `graph-induction` mode tests the previously proposed Σ-induction
proof of the **original** moving-cell reconstruction. Its constructor variable
is renamed `bcell` to avoid shadowing the original endpoint `b`. The 67-input
check terminates with an unfinished constructor-case equation, not an allocation
failure (280.268s). The remaining expression retains Sigma base-change and
native negative-index action. Thus induction alone does not close the required
reconstruction. This proof candidate adds no operational rule or evidence input.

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

The measured 6 GiB retry resolves isolated map admission. It does not check
the original equality proof or the full coupled candidate. Further normalization
diagnosis stays separate from MVP promotion unless a public consumer requires it.
The operational interfaces remain proof-free. Reconstruction, required nerve
degeneracies and production/frontend integration remain open.
