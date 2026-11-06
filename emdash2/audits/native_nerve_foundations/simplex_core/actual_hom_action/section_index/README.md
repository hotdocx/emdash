# Recursive whole index of Sigma sections

Date: 2026-11-06
Status: qualified non-library continuation; native reconstruction remains open
Owner: [computational review](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md)
Parent: [fixed-side native filler reference](../native_filler_action/README.md)
Evidence: [source pins, stages and receipts](verification.json)

Selected successor: [recursive Sigma-introduction index](../sigma_intro_index/README.md).
This page retains its own checked parent boundary.

## Construction

For an existing lax displayed map FF:E⇒D over K, the existing constructor
σ(FF)=sigma_functord_sec(FF) is a section of D pulled back to ΣE.
Write J=Hom_K(x,y), I=Hom_ΣE((x,u),(y,v)), and

```text
R = TotalOp_catd(homd_(id_E,x,u,y,v))       : Catd(O(J))
S = TotalOp_catd(homd_(FF,x,FF[x](u),y,v))  : Catd(O(J))
O(I) = Σ_(O(J)) R.
```

The [defined reference](reference.lpfragment) takes the existing intrinsic
index action of FF through Homd_index_total_family_func to obtain a displayed
map R⇒S. Applying the same Sigma-section constructor to that map gives the
whole next-Hom section. Homd_index_from_total_family_func then forms its
[index](index_before_owner.lpfragment) at the exact existing intrinsic type.
No comparison cell or equality proof is an operational input.

The [owning construction](index_owner.lpfragment) places those definitions
in the core copy and gives the existing intrinsic-index owner its constructor
computation on σ(FF). The returned section keeps the original general lax
FF action. This is a declared whole constructor computation with a defined
body, not a theorem inferred from the previous object clauses alone.

The resulting [whole comparison](whole_owner_controls.lpfragment) proves

```text
piapp1_func(σ(FF),(x,u),(y,v)) ≐ the constructed next-Hom section.
```

Its [component](index_component_controls.lpfragment) computes to the original
fdapp1_int_hom_fapp0(FF,p,u,α). A different α is rejected. The [next-Hom
consumer](next_hom.lpfragment) specializes FF to identity and recovers an
arbitrary further filler Ω through that section's action. The rule is generic
in K and E and reuses the same Sigma/Homd operations at the next level.
This finite qualification does not certify all global coherence or confluence.

This only develops the forward constructor σ(FF). It does not identify
arbitrary sections over Sigma with displayed maps or restore that retired
interface. Nor does it introduce a second transformation theory or a native
nerve inverse.

## Computational ownership repair

The index initially failed even to inhabit the section-action target. The
needed comparison is between a pullback of a negative Hom family and the
negative Hom family of a pullback. Generic [Homd base change](homd_pullback_family.lpfragment)
already checks on the unchanged parent source.

The candidate now exposes:

1. the [whole negative-Sigma presentation](sigma_hom_projection.lpfragment)
   of the existing first-Hom projection, keeping its runtime head;
2. the [whole Hom projection](pullback_hom_projection.lpfragment) of the
   stable Sigma-projection pullback family;
3. the [total-duality/pullback comparison](pullback_total_view.lpfragment),
   with a staged proof before its view; and
4. the [complete index-return comparison](index_return_view.lpfragment),
   also proved before its view, reusing the earlier coefficient-involution
   argument. An inner-postcomposition-only comparison did not suffice.

The first two are whole constructor presentations of the existing Sigma
operations; they are not justified merely by agreeing object values.

After those steps, the index typed but its component still failed. The
existing Sigma-section beta rule required a literal target-family tag.
The index supplied a proved-equal negative-Hom presentation instead.
[Inferring that target slot](target_guard_edit.json) from the stable section
constructor fixes the actual component computation. The Sigma-source and
terminal-source guards remain. Subject reduction is retained; the RHS is
unchanged. No extra equality rule was added to patch this point observation.

The [canonical native tail section](canonical_native_tail.lpfragment) also
recovers the actual moving higher filler. The [whole native Hom-family
presentation](actual_hom_canonical.lpfragment) checks on the parent runtime,
reusing the earlier [transport proof](../../../transport_native_proof.lpfragment).
That presentation was already investigated in the earlier
[moving-family work](../../../moving_family_proofs.lpfragment); it is not a
new discovery or a replacement for the actual native Hom.

## Qualification and remaining boundary

The coupled **259-input scope passes in 277.008s / 1,614,168 KiB**, receipt
`20261106T082942Z-8a7eb94b666649b08b1be2b37b3840de`. It includes the inherited
252-input scope, whole/component/next-Hom observations, wrong-family controls
and the actual native tail section. The focused next-Hom scope passes in
86.695s. These are audit sources; production promotion and broader gates
remain separate.

The [warning comparison](warning_review.json) records 2,850 critical-pair
reports versus 2,852 in the parent, with 181 replaceable patterns unchanged
and no parser issues. The two removed reports belong to Sigma_cat/tapp0_fapp0;
no rule family is added after mapping unchanged core lines. This is not a
confluence certificate. The LHS audit reports zero unreviewed slots and
79 annotated slots across 54 clauses, one fewer target guard than before.

The original **native higher reconstruction still fails**, receipt
`20261106T083725Z-73c414b8891f473cbc8d74acbd05311e`, 154.032s. All original
consumer/dependency bytes except the candidate core were retained. Its
independent Θ control passes before the original tail equation fails.
The native universal transformation's whole changing-index action still
needs a construction using the canonical Sigma data; this tranche supplies
a recursive section operation for that work, not the inverse itself.

A literal identity-FF normal form failed in the earlier reference experiment.
It is retained as `literal-unit-before`, not relabelled as a pass. It is
distinct from the qualified next-Hom Ω computation. The unsuccessful raw
moving-(A,B,Γ) annotation and the naive transport-reflexivity attempt were
presentation experiments; no replacement native category was adopted.

The orientation review used the definitions in
[Ara–Maltsiniotis, §§1.8–1.13](https://www.normalesup.org/~ara/files/joint.pdf).
Their even dual converts the oplax definition to the lax convention here.
At a 2-cell δ:g⇒h, the resulting comparison has direction
ε_r F[δ] ∘ λ_g ⇒ λ_h ∘ G[δ] ε_q. With fixed side boundaries this has the
expected α⇒β direction. This low-dimensional check is not a proof of the
whole native model. The inspected PDF hash and page coverage are recorded.

## Replay and continuation

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/section_index/replay.py --mode integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/section_index/replay.py --mode integration
```

`integration` is the selected continuation; it extends the source-pinned
parent runtime at the owning positions. Earlier passing and failed stages
have separate modes, and failed modes preserve their actual exit status.
The 300s/2GiB coupled profile and 180s/2GiB focused profile retain serial
execution, subject reduction, 64MiB file limits, no swap and explicit GC
settings. No defaults or resource ceilings changed.

Next construct the native universal transformation's complete index action
from the actual Sigma projections and this recursive section interface.
Trace the hom_identity_graph_index input through hom_con_identity_graph_sec
as well; do not infer its whole next-index behavior from its scalar action.
Retest the original higher consumer before claiming inverse progress. Do
not infer transformation equality from components, insert an inverse rule,
or pass a comparison proof into an operational map.
