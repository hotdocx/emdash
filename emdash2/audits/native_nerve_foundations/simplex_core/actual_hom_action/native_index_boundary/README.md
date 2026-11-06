# Native fixed-square component: unselected boundary experiment

Date: 2026-11-06
Status: checked component reference; unselected runtime; native reconstruction still fails
Parent runtime at this experiment: [Sigma-introduction index](../sigma_intro_index/README.md)
Evidence: [exact sources and receipts](verification.json)
Current selected successor: [whole PathOut-cone index](../pathout_cone_index/README.md).
Owner: [computational reassessment](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md)

## What this experiment establishes

For native edges q=(x,y,u), r=(x′,y′,v), write

```text
J = Hom_N(C)(q,r)             D = Hom_C(x,y′)
L(g) = tgt[g] ∘ u             R(g) = v ∘ src[g]
g = (a,b,α_g)                 α_g : L(g) → R(g).
```

The [defined whole component](component_owner_candidate.lpfragment) has type

```text
Hom_J(g,t) → Hom_D(L(g),R(t))
δ ↦ R[δ] ∘ α_g.
```

It uses ordinary strict Hom action and precomposition by the actual stored
native filler. It carries no equality or independently supplied laxity cell.
Its endpoint view is the existing protected nerve_postcomp_cell_view at its
actual owning module, not a new operational cast.

The body is admitted at the original fdapp1_int_hom_func type for
FF=tapp1_at_transf(ε_native,q), the represented identity source, and a visible
g. A candidate constructor clause exposes that whole functor. The target t
and the Hom input δ remain variable. The [focused controls](component_controls.lpfragment)
recover the original stored α_g by functor-first evaluation at id_g.

This is **not** the whole index over varying g. That distinction matters even
though this component is a genuine whole functor rather than a point function.

## The exact missing whole interface

Let K=N(C), E=Hom_K(q,−), D₀=Hom_C(x,tgt(−)), and
FF=tapp1_at_transf(ε_native,q). The required negative-index map is

```text
U_t : Functord(
  native_uncurry_source(K,E,q,r,id_q,t),
  native_uncurry_target(K,E,D₀,FF,q,r,id_q,t)
).
```

These are the existing whole TotalOp_catd(homd_) families over O(J).
After the unit and endpoint readings, their object formulas are

```text
S_t[h] = O(Hom_J(h,t))
T_t[h] = O(Hom_D(L(h),R(t))).
```

The operational families retain their actual Homd action; these displayed
object formulas do not introduce pointwise replacement families. A definition
of U_t must come from the actual native Sigma data. Applying
Homd_index_from_total_family_func(J) would then give the existing whole
fdapp1_int_presheaf_arrow type. Referring back to that opaque native index
would be circular, and supplying U_t as an extra input would not construct it.

The fixed-g component above gives the expected local body of U_t. It does
not supply the action when h itself changes. That action is where the native
higher filler must be retained. Neither its successful type nor recovery at
id_g closes the original higher-reconstruction equation.

## Projection and identity findings

The first actual-type annotation failed at p∘id after total duality had erased
the identity's category tag. Two [candidate unit instances](total_precomp_unit_candidate.lpfragment)
at the existing whole/capped precomposition owners clear that mismatch.
They retain the actual O(A) source guard. The next endpoint mismatch is
handled by the existing native endpoint view. Its protected visibility
requires placing the definition inside the original native module; the
external-helper attempt was rejected and was not worked around by changing
visibility.

The [boundary check](boundary_controls.lpfragment) also records a separate
limit: the general capped fdapp1_int_hom_fapp0 call does not runtime-convert
to this candidate's body for arbitrary δ. The whole-functor projection and
identity observation must not be advertised as a complete projection ladder.
This is not identified as the cause of the whole native inverse failure.
No additional capped bridge was added merely to grow the passing scope.

These rules are **unselected**, including both total-dual unit instances.
The source at this experiment remains the pinned Sigma-introduction replay;
the later PathOut-cone continuation is linked above. The
experiment is retained as a checked component reference and an exact boundary,
not another layer in the active runtime or a production promotion.

## Evidence and working decision

- Component scope: `20261106T131859Z-1846d25d789048749aa2f641da5867c7`,
  98.677 seconds; whole actual type, original filler extraction and typed
  total-dual units pass, with an arbitrary-loop noncollapse check.
- Boundary scope: `20261106T133215Z-9ad3466bae244dca9276db23e3e69ea1`,
  92.518 seconds; whole component equation passes and the general capped
  nonconversion is recorded explicitly.
- Original native retry: `20261106T132057Z-341c264ab29b45f0a6528364954dc592`,
  164.367 seconds; its original changed-filler control passes, then the same
  original higher-tail equation fails. The core and native owner are the only
  changed inherited inputs relative to the selected parent's retry.

The [warning comparison](warning_review.json) is diagnostic only: 2,087
critical-pair reports versus 2,058, and 179 replaceable patterns versus 176.
Those 29 additional overlap reports are not coupled-qualified. Its before
scope completed the same imported runtime and then failed the new annotation;
that is not a green whole-target baseline. Strict LHS review reports no
unreviewed compound slots; the source guards and constructor pattern were
also inspected directly. No coupled aggregate was run for this unselected
experiment. Subject reduction, serial execution, 180s/2GiB bounds, file limits,
no swap and explicit GC settings remain in force.

Next work must construct U_t as a whole displayed map from the actual native
Sigma structure and check its changing-square action. Keep the separate
identity-graph input in that trace. Further fixed-g component or scalar-unit
patches are not substitutes for that construction. Do not invent a reconstruction
inverse rule or add a supplied whole-index contract as its implementation.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/native_index_boundary/replay.py --mode boundary --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/native_index_boundary/replay.py --mode boundary
```

Other modes retain `naive-before`, `component` and `native-pending`. Failed
modes preserve their nonzero outcomes. Resume implementation from the current selected
continuation, applying this unselected experiment only when explicitly investigating
its recorded component boundary.
