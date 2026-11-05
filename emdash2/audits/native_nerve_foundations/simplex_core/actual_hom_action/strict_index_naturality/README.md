# Whole index square for a strict displayed map

Date: 2026-11-05
Status: focused and coupled whole-square qualification passes; native higher-tail comparison remains open
Parent: [whole identity-graph index](../identity_graph_index/whole_target/README.md)
Evidence: [source-pinned replay record](../verification.json)

Current continuation: [strict-input intrinsic cell computation](../strict_index_cell/README.md)
now checks at its actual owners. The specialized raw-action annotation and
native reconstruction remain open. The sections below retain this earlier
whole-square proof boundary.

## Required calculation

The actual native higher-tail failure includes intrinsic index arrows of
strict displayed maps used by the Sigma-parameter and base-change owners.
Their [fixed-index Hom actions](index_profile.lpfragment) already compute. This audit isolates their
whole index naturality without changing the profile of general FF.

For U:E⇒D in Cart(K,Cat_cart), fix x,y,u,v and write

```text
I = Hom_K(x,y),  F = U[y]
T_E(p) = E[p](u)
T_D(p) = D[p](U[x](u)).
```

The whole transport comparison is

```text
F ∘ T_E ≐ T_D.
```

For α:p→q in I, the required square compares complete functors:

```text
pre_(T_D[α]) ∘ F_(T_E[q],v)
  ≐ F_(T_E[p],v) ∘ pre_(T_E[α]).
```

It is the square of the original fdapp1_int_presheaf_arrow(U), read in
P(I)=Op_cat(Functor_cat(I,Op_cat(Cat_cart))). The equality direction is
reversed when passing from this negative coefficient to the ordinary
precomposition calculation. No truncation of K, invertibility of α, or
strictness of arbitrary ambient transformations is assumed.

## Owners and proof boundary

The [generic precomposition-intertwining proof](precomp_paths.lpfragment) uses only the preceding
mapped-arrow comparison and strict functoriality. It does not require a new
runtime rule for composed precomposition.

Three structural proof-time views are added at existing semantic owners:
the [whole post/left reading](whole_strict_naturality_view.lpfragment) for an actual strict_transfor input, and [whole
fixed-object evaluation](cart_evaluation_views.lpfragment) of Cartesian precomposition and postcomposition.
These are explicit whole interface additions, not theorems inferred from
their object values. The corresponding capped computations already exist.
The post-evaluation pattern follows the existing left-associated normal form;
the earlier right-associated pattern failed to match and is unselected.

From these views, the [complete transport comparison](transport_derivation.lpfragment) is derived by lifting
whole functor equalities through evaluation and composition. That proof
checks before its [consumed comparison view](transport_curve_view.lpfragment) is added. A [sufficient congruence](precomp_congruence.lpfragment)
at hom_precomp_along_func then permits comparison of the complete acting
functors while retaining the base, target, endpoint and actual arrow. It does
not assert injectivity or recover a functor from one of its actions. The
earlier mapped-arrow/identity comparison is still exercised by the proof.

The [original index square](square_derivation.lpfragment) is derived from the transport comparison and
generic precomposition intertwining. Operational symbols take no equality
proofs, and there are no new primitives, runtime rewrites, profiles or
coefficient universes. The added views retain their proof-time role.

[Negative controls](controls.lpfragment) reject the post/left reading for an arbitrary lax
transformation, an unrelated evaluated point, a different postcomposing
functor, and a replacement for `U[x](u)`. Source and target family data remain
part of every comparison.

## Still required

Equality of the square's boundaries does **not** by itself make its chosen
directed comparison cell an identity. The next task is the actual extracted
index naturality cell of this strict-input constructor, including its total
dual, at the existing intrinsic-action owners. It must be qualified as a
constructor computation; no identity cell or inverse may be supplied by a
caller. General lax FF and the identity-graph section remain lax.

Whole native reconstruction, the second walking inverse and the remaining
nerve equivalence obligations are still open. This is a non-library audit;
production sources, main and frontend/book pins are unchanged.

## Evidence and replay

The whole transport derivation checks before its reflection/congruence views
in 40.407s, receipt `20261105T200127Z-020aded496a545a0b24540b4ecd3eace`.
The focused whole-square qualification and four negative controls pass in
41.792s, receipt `20261105T200812Z-d1ea15e4805348f2b521ddc4aad15a24`.
The coupled **228-input scope passes in 152.453s / 1,451,552 KiB**,
receipt `20261105T201639Z-59abe99e9353419999e33d7098b6c4f3`.
Compared with the preceding 218-input scope, warning counts and term-head/
rule-family inventories are unchanged: 2,796 critical-pair reports and 181
replaceable patterns, with no parser issues. The inferred-slot audit has zero
unreviewed candidates; the owner-specific patterns were also reviewed. This
is not a confluence or performance-improvement claim.

The actual native retry fails in 78.280s, receipt
`20261105T201446Z-3359c79e7b1b4a92a4341c1c59332f42`; this is not an inverse
qualification. Prior failed formulation/matching attempts and their immutable
source snapshots are distinguished in the verification record.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode strict-transport-derived --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode strict-index-square-qualified --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode strict-index-native-pending --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode strict-index-integration --assemble-only
```

The focused profile remains 180s/2GiB; the coupled scope uses the existing
300s/2GiB profile. Subject reduction, serial execution, 64MiB file limits,
no swap and the pinned checker are retained. Serial admission waits are
separate from checker time; no host-load or tooling adjustment was made.
