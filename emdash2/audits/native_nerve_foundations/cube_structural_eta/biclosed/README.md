# All-degree cubical comparison on the selected biclosed core

Decision: 2026-11-06; qualification: 2026-11-07 UTC
Status: qualified non-library levelwise comparison at arbitrary internal dimension, including zero
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

The user selected **Use a biclosed core interface (Recommended)**. This
supersedes the requirement to derive left closure from the earlier smaller
right-closure interface. The choice concerns generic core closure structure;
the native/geometric cube inverse is still derived.

## Declared core and actual maps

Write G(A,B) = Functor_oplax_cat(A,B). The [generic maps](generic_maps.lpfragment)
extend the existing walking-first curry construction to an arbitrary first
shape I:

```text
Curry(I,B,C)   : G(I⊗ᴿB,C) → G(B,G(I,C))
Uncurry(I,B,C) : G(B,G(I,C)) → G(I⊗ᴿB,C).
```

Uncurry is the existing `nerve_left_uncurry_func`. The generic Curry uses the
same coevaluation, whole postcomposition and precomposition body as the old
walking map; its I=WalkingArrow specialization computes to that original map.
The new [interface](interface.lpfragment) declares the two whole core laws:

```text
Uncurry ∘ Curry ≐ id
Curry ∘ Uncurry ≐ id.
```

These are explicit structural assumptions, matching the existing whole
right-closure β/η interface. They are not relabelled as consequences of point
readbacks or of native-arrow η. No runtime inverse cut or unification rule is
added. The operational maps acquire no comparison-proof arguments.

The [independent controls](generic_controls.lpfragment) are imported before
those declarations. They retain the original transformation component at
each tensor coordinate, reject replacement by an unrelated transformation,
and retain an iterable next Hom with its higher input. The earlier concrete
Gray interchanger consumer is also preserved.

This is the selected fixed-parameter closure boundary. It does not establish
all tensor/parameter/index coherence or a full monoidal theory automatically.

## Derived all-dimensional result

The [positive-degree proof](positive_inverses.lpfragment) uses genuine internal
Nat induction. Its state contains the two inverse proofs for the existing
maps, not a replacement decoder or encoder. At a successor, the existing
isomorphism-composition operation combines:

1. the selected left-closure isomorphism;
2. the recursive comparison at coefficient G(WalkingArrow,C);
3. the already proved walking-shift isomorphism.

Composing with the native/iterated-walking inverse then gives the original
positive geometric/native maps as actual inverse data.

The [all-degree construction](all_inverses.lpfragment) includes the genuine
terminal zero shape and its previously derived evaluation/constant inverse.
For arbitrary C and internal n it produces:

```text
IsoEvidence Cat_cat
  (nerve_geometric_cube_cat C n)
  (CubicalLevel_cat C n)

to   ↝ nerve_geometric_cube_decode C n
from ↝ nerve_geometric_cube_encode C n.
```

`nerve_geometric_cube_omega_along` fixes that same original decoder as its
forward map. Both whole round trips hold at every internal n. The native
levels remain independent iterated native totals; geometric levels remain
the mapping categories of the original fixed-bracketing shapes. No category
identification G(1,C)=C is installed.

The proof closure excludes the optional `diagram_postcomposition_exchange_path`
and `nerve_right_curry_target_naturality` assumptions, as well as the alternative
right-closure-family comparison. Their audits remain useful derivation
history; they are not prerequisites of this selected cubical proof.

## Qualification and replay

| Scope | Inputs | Time | Peak receipt RSS | Receipt |
| --- | --- | --- | --- | --- |
| All-degree inverse | 76 | 255.360s | 1,169,316 KiB | `20261107T001836Z-de3e8da282f54ac891542fd68bd56116` |
| Coupled cube, zero and graph controls | 81 | 253.802s | 1,168,908 KiB | `20261107T003141Z-85197d8d599f4ac9b7e6b35a4edffc75` |

Both scopes pass with subject reduction, warnings, serial execution,
450s/2GiB, 64MiB per file, no swap and `OCAMLRUNPARAM=o=20,v=1024`.
Actual inverse projections are checked at variable n. The independent native
Ω normal form remains intact. No global resource default changed.

The zero replay restores three previously qualified owner fragments: whole
constant evaluation, constant precomposition, and the paired Odd/Even
constant projections. They add two proof-time unification clauses and two
runtime clauses to the copied sources. The biclosed laws and Nat proofs add
no rewrite or unification clauses. Production sources remain unchanged.

Warning inventories match between the two scopes: 2,585 critical pairs and
181 replaceable patterns, with no parser issues. All nine newly visible
family kinds against the smaller walking-cube scope occurred in the earlier
geometric audit. These inherited overlaps remain promotion obligations;
matching counts do not certify confluence.

The all-degree definitions import their actual reverse-map owner instead of
an unused mixed-inverse reviewer. Terminal-specific controls retain every
assertion while omitting their unused generic intrinsic-unit-suite import.
The broader unit suite retains its separate recorded qualification.

Authoring failures are distinguished in the manifest: an interrupted run
after discovery of a missing direct import, an under-inferred dependent pair
motive, and an omitted existing constant-evaluation fragment. None is a
mathematical counterexample or a completed acceptance scope.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode biclosed-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode biclosed-integration
```

## Remaining goal

This completes the non-library levelwise cubical inverse construction, not
the whole same-index nerve equivalence. Whole target/lift and same-index face/degeneracy coherence,
the simplicial core comparison, independent raw higher-action diagnostics,
production/frontend integration and final documentation remain required.
The next core-feasibility priority is simplicial reconstruction before more
face/degeneracy expansion. The optional earlier curry-view comparison must
not be silently reinstated as a prerequisite of the selected biclosed route.
