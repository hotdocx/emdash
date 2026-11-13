# Direct native coefficient face recursion

Date: 2026-11-13
Status: qualified non-library whole native face construction relative to explicit coefficient interfaces; face coherence and production promotion open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [independent faces and native first face](../face_index/README.md)

Current continuation: the [identity and endpoint-unit audit](../face_coherence/README.md)
now qualifies all-dimensional native identity and the distinguished
source/target coefficient unit views, with whole triangle-vertex equations.
The earlier scope below retains its exact original boundary.

The next native face must remain whole in the changing coefficient category,
so it can be lifted through `native_simplex_step_operator`. The previous
first-face component has an actual Sigma/PathOut body. The candidate
[coefficient interface](coefficient_interface.lpfragment) internalizes that
map and the negative-total base projection using two canonical strict
transformations on the existing Cartesian coefficient category. Each has a
two-stage component ladder, ending at the already defined map. Their whole
strict naturality is declared structural internalization, not derived from
pointwise values.

One explicit coefficient-unit agreement compares `Step(id)` with the
existing `nerve_native_arrow_coeff`. It is proof-time only and constrained to
the actual identity coefficient; it is not inferred merely from equality of
category values. The original runtime owners and native arrow map remain.
No arbitrary coefficient is identified with the identity. The agreement
allows the unchanged degree-one presentation to coexist with the uniform
step construction. Compatibility of further distinguished coefficient maps
and full face laws remains to be qualified rather than supplied here.

The [raw face recursion](recursion.lpfragment) then uses only composition,
Step applied to the preceding whole face, the first-face coefficient, and the
first-vertex coefficient. Public code reversal is reused from the geometric
work solely to preserve index conventions. No geometric encoder, decoder,
shape realization or inverse is in a native face body.

The [consumers](controls.lpfragment) require both old vertex maps and all
three existing triangle face maps, whole naturality for an arbitrary strict
coefficient functor, and rejection of unrelated endpoints/coefficients.
The [naturality consumer](naturality.lpfragment) keeps the parameter map U
whole in the generic deletion/projection identities and independently reads
Step(id)'s actual native edge computation. The coupled source retains the
previous all-dimensional simplex inverses and geometric faces.

These are candidate structural interfaces with derived face operations, not
a claim that all new coherence follows from the previous projection rules.
Whole native face identity/composition, native/geometric compatibility,
augmentation, indexed assembly and final integration remain open.

The next concrete coherence slice must compare `native_simplex_drop_coeff(id)`
with the old arrow-target coefficient and `native_simplex_apex_coeff(id)`
with the old arrow-source coefficient. Those two agreements are **not**
installed by the current `Step(id)` unit view. They are needed when the
operator naturality paths meet the zero-dimensional face definitions;
pointwise recovery of the triangle maps does not establish them.

## Current execution evidence

The 44-input native-face source passes in 242.724s / 375,384 KiB at
450s/2GiB, receipt `20261113T085859Z-3d3ce56c11c6462789238c0d06ecdd66`.
The 152-input combined source passes in 853.248s / 1,648,540 KiB at the
preceding 900s/2GiB profile, receipt
`20261113T090509Z-89f95d79e50347ddbbfd05d0ac5652a2`. All 147 parent inputs
remain byte-for-byte identical. The complete warning inventory is unchanged:
2,899 critical-pair reports and 181 replaceable patterns, including matching
families, heads and locations and no parser issue. The native Ω normal form
is retained. The first parent import takes 829.32s; the added interface and
consumers contribute about 24s. This is cumulative checking cost, not a
single native face evaluation benchmark.

The source uses SR, warnings, serial execution, 64MiB/file, no-swap
containment and `o=20,v=1024`; no default or named resource profile changes.
Removing only the coefficient-unit agreement fails in the keep-face
constructor at `native_simplex_face_coefficients.lp:72:99`, with four remaining
`Step(native_simplex_coeff zero) ≡ nerve_native_arrow_coeff` obligations.
Receipt `20261113T091948Z-d0d363e61bb04faea3c0c0d0ea803d34` records the expected
failure in 163.226s / 374,152 KiB at 450s/2GiB. Its warning categories, families,
heads and locations match the focused positive scope exactly. This establishes
that the present recursive interface needs the unit agreement; it does not
prove that agreement from lower operations. The arbitrary-coefficient guard
still rejects H in place of id. No other clause is removed by that control.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_recursion/replay.py --mode native-faces
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_recursion/replay.py --mode native-face-integration
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_recursion/replay.py --mode without-unit-agreement  # expected type failure
```

The source-pinned manifest retains the exact conditional contracts, input
closures and receipts. The copied kernel, production owners, tools and
historical replays are unchanged. No completion of full native face coherence,
augmentation or the indexed nerve equivalence is claimed here.
