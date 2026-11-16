# Structural whole native negative index

Date: 2026-11-16
Status: whole interface, round trip and fixed-square projection ladder coupled-qualified; varying-square higher action and original reconstruction remain open
Parent: [whole negative-index template](../negative_index_action/README.md)
Authority: [selected structural boundary](../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md#selected-primitive-boundary)
Plan: [native continuation](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Interface and assumption boundary

The user selected generic higher-action coherence and whole native
negative-index internalization as permitted core interfaces on 2026-11-15.
This audit implements that selection directly. It does not require deriving
U_t through the auxiliary relative-arrow/prewhiskering construction.
The [prewhiskering review](../prewhisker_action/README.md) remains unselected;
none of its copied-core changes is imported here.

Put N=N(C), q,r:N, J=Hom_N(q,r), E=Hom_N(q,−),
D=Hom_C(src(q),tgt(−)), and FF=tapp1_at_transf(U_C,q).
The actual declarations are

```text
S_t = native_uncurry_source(N,E,q,r,id_q,t)
T_t = native_uncurry_target(N,E,D,FF,q,r,id_q,t)

nerve_native_negative_index(C,q,r,t) : Functord_O(J)(S_t,T_t).
```

S_t and T_t are aliases of the existing **whole** Homd/total-family owners,
not objectwise replacement families. The new whole constructor is declared
structure. Its type retains the conventional-lax displayed profile over O(J).
It takes only C,q,r,t: no equality proof, supplied comparison, or independent
laxity witness is an operational argument.

For q=(x,y,u), r=(x₁,y₁,v), let R(h)=v∘src[h] and L(h)=tgt[h]∘u.
At h=(a,b,α), its component is the total dual of the existing defined functor

```text
Hom_J(h,t) → Hom_(Hom_C(x,y₁))(L(h),R(t))
δ ↦ R[δ] ∘ α.
```

The target t and the full Hom input δ remain variable. The component is the
previously constructed native-square Hom map, admitted at the actual original
Homd endpoints. Its protected endpoint view stays in the native owner.

## Whole integration and projections

`nerve_native_intrinsic_index` is defined by the existing inverse
index/total-family functor applied to U_t. A generic typed conversion is
introduced before native specialization; the initial inline version failed
by forcing the unrelated target t to a canonical pair. The staged definition
passes without changing any family or adding proof arguments.

The native `fdapp1_int_presheaf_arrow` selects this whole index. Interpreting
it back through `native_uncurry_hom_map` agrees with **the whole U_t** by typed
reflexivity. The first component and its represented-identity value compute;
the latter recovers the original stored α.

The two lower owners `fdapp1_int_hom_func` and `fdapp1_int_hom_fapp0` need
constructor-specific companion clauses because the generic projection can
select those stable heads before the whole index unfolds. The before scope
fails at that whole lower-owner observation. Both companions use the same
checked component body and preserve δ. Whole-first and capped-first
observations then pass. This is one projection ladder, not an independently
supplied point action.

The changed-filler control holds the actual endpoint carrier fixed and reads
β through the existing protected native cell view. Both candidate terms are
independently typed in that carrier before typed negation. Comparing separate
α- and β-square inputs directly initially failed at the image endpoints; that
failure was not counted as a noncollapse result.

## Qualification boundary

The selected focused scope passes in 76.485s / 346,372 KiB, with subject
reduction, under 450s/2GiB. It includes the complete whole index round trip,
variable-t component, represented-identity recovery, both lower projections,
and the explicitly typed changed-filler guard. Source pins, intermediate
failures and replay are in `verification.json`.

The main core `emdash3_2.lp` remains byte-identical to the parent qualified
copy (`5cbcefe6347197fbfba4dad0d7723c56024e0959576f608da1dd62cc838cec91`).
Only `native_nerve_realization_review.lp` changes among inherited sources.
The rule-pattern audit finds no unreviewed inferred-slot clauses; the native
constructor and total-dual identity guards were also reviewed directly.

The 582-input coupled scope passes in **406.287s / 1,494,936 KiB** under
2400s/2GiB. All 577 prior inputs remain, and only the native owner changes
among them. All 13 printed normal forms and all warning inventories are
unchanged (3,074 critical-pair reports, 181 pattern suggestions).

**Still required:** the computation of this whole index when the square h
itself varies and the original moving-cell reconstruction. The declared whole profile does not by itself prove the
original higher-cell readback. Required degeneracies and production/frontend
integration also remain open. This audit is not production promotion.

The unchanged original moving target was retried under its existing
450s/3GiB profile after checking host headroom. It still fails in the imported
`native_strict_cell_native_pending.lp` higher-tail proof (145.441s /
1,200,816 KiB). The original target bytes are unchanged. The full-implicit
inspection passes in 129.575s; its exact normal form is recorded in
`original_inspection.json`. It contains one U_t, as the displayed map inside
the higher Hom action of `sigma_map_func`, and no remaining `tapp0` projection
of U_t. Thus the component guard was not the cause of that residual. Next
trace the actual Sigma-map Hom consumer and the varying-square action; do
not count the declared whole profile as proof of the original readback.

```bash
python3 emdash2/audits/native_nerve_foundations/native_negative_index_core/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/native_negative_index_core/replay.py
```

The replay keeps explicit subject-reduction, serial, no-swap and file-limit
settings. Failed modes reproduce their nonzero outcomes; no expected failure
is substituted for a positive qualification.
