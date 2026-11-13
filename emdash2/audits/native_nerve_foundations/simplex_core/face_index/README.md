# Whole simplex faces on the corrected native/geometric presentations

Date: 2026-11-13
Status: qualified non-library nonempty geometric faces, reversal and direct native first face; whole index coherence and promotion remain open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [all-dimensional simplex comparison](../join_core_universality/README.md)

## Shape and index conventions

The actual geometric shapes remain `native_join_simplex_shape(n)`: dimension
zero is Terminal, dimension one is the existing WalkingArrow, and higher
successors prepend a terminal join. They have n+1 vertices. The public
`FaceCode(p,n)` instead counts vertices and its constructors append a final
vertex. The [reversal](reverse.lpfragment) acts on that same indexed syntax;
it is not a second index or a permutation of geometric categories. Its
[derived involution](reverse_laws.lpfragment) is included in the coupled check.

The [operators](operators.lpfragment) use the existing join inclusions and
`join_map_func(id_1,F)`. Nat cases expose the original terminal/walking/positive
presentations without carrying category-equality witnesses or assuming join
associativity. The [interpreter](maps.lpfragment) constructs

```text
FaceCode(p+1,n+1) → Functor(J_p,J_n)
                         ↓ precomposition
Functor_oplax(J_n,C) → Functor_oplax(J_p,C).
```

Reversing the raw word before interpreting skip/keep on prepended apices
preserves the original vertex order. Its four constructor clauses return
whole shape functors. Restriction and the complete code-Hom functor are built
from existing `oplax_precomp_func` and `path_lift_func`. No native encoder,
decoder, equivalence or boundary proof is an input.

The [focused consumers](controls.lpfragment) check the public two vertices,
all three triangle edges and their endpoints, complete code-Hom projection,
and an arbitrary non-strict diagram transformation after restriction.
The triangle is the current `Join(1,WalkingArrow)`; it is not silently replaced
by the older `Join(WalkingArrow,1)` shape.

The 107-input focused source passes in **391.500s / 986,840 KiB**, receipt
`20261113T080438Z-3e355bf7461e4b8397e5348327e1b44d`, with SR, warnings and the
explicit 450s/2GiB profile. The four new interpreter clauses generate no
warning at their owners. The same-order omission run removes exactly those
four clauses and fails at the first public vertex observation
(`native_geometric_simplex_face_controls.lp:4:0-5:42`), receipt
`20261113T082415Z-c8b536833ad44f53810c577b3874e961` (390.925s / 973,900 KiB).
Both warning inventories are identical: 2,911 critical-pair reports and 181
replaceable patterns, with the same rule families, term heads and locations,
and no parser issues. The omitted-source failure is an intended missing
computation control, not a semantic counterexample. A different import order
in the larger cubical run is not used as the exact baseline.

## Direct native first face

The [native construction](native_drop_first.lpfragment) generalizes the old
triangle face12, using its same family of PathOut target projections:

```text
H : Cat_cart → Cat_cart
Step(H)(C) = S⁻_(T C)(H ∘ PathOut_C)
drop_apex(H,C) : Step(H)(C) → H(C)

(x,u) ↝ H[PathOut_C(x) → C](u).
```

Whole Cartesian postcomposition by H forms the family map. Existing total
duality, Sigma mapping and the constant-product projection produce the total
map. Nat elimination extends it to `NS_(n+1)(C) → NS_n(C)`, using the existing
arrow target map at n=0. At n=1 it is the original triangle face12.
No new native face primitive, profile, inverse or rewrite is declared.

## Qualification boundary and next step

The [combined program](integration.lpfragment) retains the existing
all-dimensional simplex inverse package, adds the geometric faces and reversal
proof, and checks native constructor/low-dimensional recovery. It passes in
**654.427s / 1,583,448 KiB**, receipt
`20261113T081151Z-5b6aea631c5b44539e22660605f2d691`, retaining the native Ω
normal form. All 140 inputs shared with the preceding coupled cubical
checkpoint remain byte-for-byte identical. The coupled warning inventory has
2,899 critical-pair reports and 181 replaceable patterns, with no report at
any new face owner and no parser issue. Its first import takes 653.61s; the
new consumers add less than one second afterward. The focused first import
similarly takes 390.88s of its 391.500s run. These are cumulative dependency
costs, not isolated map-evaluation timings.

The 147-input scope uses explicit 900s/2GiB headroom:
the smaller 107-input target already took 391.500s. Memory and normal checker
defaults stay unchanged; execution remains serial, SR/warning-enabled,
64MiB/file, `o=20,v=1024` and no-swap contained.

This slice does not yet provide all native faces, whole face composition,
geometric/native compatibility, or the augmented empty level. Identity on the
walking join still presents as `join_map(id,id)`; no whole join eta/identity
rewrite is added to disguise that obligation. Use the selected terminal-join
universality when qualifying that comparison. The separate `Step(id)` versus
native-arrow coefficient presentation also remains relevant when internalizing
the full native recursion. Same-index assembly, degeneracies and production
promotion remain open.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_index/replay.py --mode geometric-faces
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_index/replay.py --mode face-index-integration
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_index/replay.py --mode without-interpreter  # expected failure at first vertex
```

The manifest pins the corrected audit kernel from the profiled inverse-core
checkpoint. Production sources, historical replays and the paused donor
worktree are unchanged.
