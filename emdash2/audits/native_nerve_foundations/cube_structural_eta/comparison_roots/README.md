# Computational comparison constructors over the semicube index

Date: 2026-11-13
Status: qualified non-library construction interface; independent-root inverse obligations remain uninhabited; selected core inverse continuation linked below
Parent: [whole geometric family](../whole_family/README.md)
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Construction interface

Write J = Op_cat(SemiCubePlus_cat), G for the geometric whole family and N
for the native whole family. The [candidate constructors](roots.lpfragment)
have types

```text
D : StrictTransfor(J, Cat_cart, G, N)
E : StrictTransfor(J, Cat_cart, N, G).
```

These are declared synthetic internalizations of the original level maps and
their independently qualified whole-Hom boundaries. They are not derived
terms of a general transformation-introduction operator. Their chosen strict
profile is specific to these canonical comparisons; the ambient Transf and
Functord classifiers remain conventional lax. The constructor takes only C,
with no path, square, supplied component family, inverse witness or profile
argument. A new nerve-equivalence or cancellation axiom is not introduced.

The component rules return exactly the previous Nat-indexed decoder and
encoder, including the genuine terminal zero case. The whole off-diagonal
rules select the conventional pre/right presentation:

```text
D₁(n,p) ↪ post(Dₚ) ∘ G₁(n,p)
E₁(n,p) ↪ post(Eₚ) ∘ N₁(n,p).
```

Their post/left presentations are proved using the preceding complete
index-Hom comparisons, without adding a face-specific unifier:

```text
D₁(n,p) = pre(Dₙ) ∘ N₁(n,p)
E₁(n,p) = pre(Eₙ) ∘ G₁(n,p).
```

The six projection clauses use the existing component and Hom-action ladder.
Two capped companions address the competing `fapp0(tapp1_func(...))` order.
The [omission control](projection_before.lpfragment) retains the same whole
and component pattern without the capped clause. It distinguishes a whole
projection from direct capped runtime computation. No whole-action owner is
replaced by a single scalar-only action, and no ordinary lax square is erased.

## Derived inverse observations and exact remaining obligation

The whole composites E∘D and D∘E use the two actual comparison constructors.
Their component cancellation paths are the original levelwise inverse laws.
The [generic proof helper](endomorphism_hom.lpfragment) additionally derives
complete Hom-action cancellation from the conventional pre/right reading:

```text
η : F ⇒ F, η[y] = id  ⟹  η₁(x,y) = F₁(x,y).
```

It is a proof-only theorem using the existing unification view, congruence
and Hom identity computation. It introduces no rule or assumption. Applying
it to the two composites gives their complete index-Hom actions equal to
the identity transformation's actions. The original component paths are
used only in proofs, not carried by the comparison maps.

This does not identify arbitrary transformations from their components or
off-diagonal action: a general lax transformation also has its directed
post/left comparison. Nor does it establish coherence of these inverse
paths as a whole modification. `NativeGeometricRootBeta` and
`NativeGeometricRootEta` specify the remaining inverse equations in the
ordinary category Functor_cat(J,Cat_cart); neither is supplied an inhabitant.
A stronger Cartesian inverse statement is not imposed as a goal requirement.

This checkpoint did not use the inherited `strict_transf_pointwise_*`
assembly. On 2026-11-13 the user selected the [profiled inverse-core
continuation](../inverse_assembly_review/README.md), restricted to this strict
decoder and preserving every original level encoder. It supplies a canonical
whole encoder whose whole laws use that generic core assumption. The two
uninhabited independent-root obligations above remain reference questions;
they are not prerequisites for the selected canonical-inverse package.
No unrestricted component-extensionality principle is added.

## Qualification

The first source check validated the constructor declarations and preceding
proofs, then failed in an under-specified capped diagnostic with KIND/type
inference errors (322.916s, receipt
`20261113T020424Z-9ce85ccb2fe14ada846947b08f5d3539`). This is not classified as
a semantic counterexample or as the measurement of the projection overlap.
The revised diagnostics give their known categories and family endpoints
explicitly; the separate omission control measures the capped overlap.

The generic proof helper passes independently in 84.478s, receipt
`20261113T021412Z-19b77bcf22a64a4da252fccaa5717ee6`, at the established explicit
450s/2GiB nucleus profile (3 inputs, 315,084 KiB). The next coupled attempt
checked the omission control and constructor clauses but stopped while
inferring the anonymous family indices in the Hom-cancellation proof
(346.203s, `20261113T021538Z-1785ff2c3fb545f885e9b3813c9d6489`). The revision
states those known indices explicitly in proof terms; it adds no inference
rule or family coercion. That revision passed both whole-Hom cancellation
proofs, then stopped in the bare unit assertion (335.897s,
`20261113T022514Z-479f64c6fab34d698dd3477b3961a3d5`).

The index rewrites its identity to a face code. The selected unit comparison
therefore follows the existing native nerve's proof-time treatment: map the
actual whole family's `fapp1_id_path` through postcomposition by the retained
level map. The raw unit assertions remain recorded failures, not mathematical
disequalities or qualified runtime normal forms. Explicit typing and derived
unit paths are checked separately. No code-identity runtime clause is added.
The [base-composition consumers](composition.lpfragment) likewise use the
existing whole-family composition path and generic associativity to compare
the complete resulting functors through both action orders.

The coupled target retains the 248-input parent,
including actual inverses, word proofs, arbitrary-directed-source guard and
native higher-data controls.

The final **253-input coupled scope passes in 486.733s / 1,654,204 KiB**,
receipt `20261113T025559Z-65c631f5774a442d9bfb36e70411c756`. Every parent input remains byte-identical,
and both retained higher-data normal forms pass. The final source explicitly
uses the public identity code, supplies both path endpoints and retains the
known category endpoints in the capped rules' right-hand sides. The preceding
staged attempt with generic identity spelling remained unsuccessful
(382.723s, `20261113T024155Z-2b60e2803a2f4fac93885fbd677e5be5`). These revisions
are framing changes, not additional core laws; their individual contribution
was not separately measured.

The warning inventory is 2,936 critical-pair reports and 181 replaceable
patterns, with no parser issue. The four added reports are confined to the
capped `tapp1_fapp0` / generic identity overlap. Two leave the identity source
unconstrained; the other two place a comparison transformation in the index's
Nat object slot. Typed unit values and their derived paths check. The bare
unit comparisons remain expected failures, so runtime joining of the reported
pairs is not claimed. This is bounded interaction evidence, not confluence.

The final check retains 1200s/4GiB, SR, warnings, `o=20,v=1024`, serialization,
64MiB files and no swap. Available host headroom was 16–17GiB. The two capped rewrite declarations, including warning analysis, took 1.19s
and 0.88s; other new non-import commands remain below 0.5s. Defaults and
named profiles are unchanged.
Exact source assembly and guarded parse also pass.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode comparison-root-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode comparison-root-integration
```

`endotransfor-hom-component` replays the three-input generic proof separately.

## Continuation

Qualify the whole inverse modifications with their actual components and
index coherence, then package the original maps as the common-index
equivalence. The current constructor admission is explicit and is not itself
a proof of that equivalence. Coefficient variation, simplicial coherence,
required degeneracies, raw intrinsic framing and production/frontend/final
integration remain required. This audit does not close NF-3C.
