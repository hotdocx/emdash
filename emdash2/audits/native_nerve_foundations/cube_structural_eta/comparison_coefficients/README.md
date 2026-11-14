# Cubical comparison across coefficients

Status: qualified non-library coefficient comparison, 2026-11-14.
Parent: [current geometric and native source integration](../geometric_coefficients/README.md).

This construction follows the existing walking factorization. Whole walking
coefficients iterate the existing oplax walking-diagram operation. The
walking observer and shift are constructed by Nat recursion and actual
Cartesian whiskering. Their components compare with the original operational
maps; no equality of category presentations is used as an operational cast.

## Generic closure boundary

The left-curry coefficient is a declared coherent internalization of the
selected biclosed core:

```text
L_(I,B) : StrictTransfor Cat_cart Cat_cart
            G_(GrayTensor_R(I,B)) (G_B ∘ G_I)
L_(I,B)[C] = nerve_left_curry_func(I,B,C).
```

Its component, complete parameter-Hom and capped projections retain the
existing left-curry map. A fixed-F comparison is independently derived from
the earlier whole parameter laws before this owner is declared. That
comparison is not used as component extensionality: the coherent Cartesian
parameter profile of this generic closure operation remains explicit
structure. No nerve-specific comparison or inverse law is declared.

## Derived nerve comparison

Positive geometric-to-walking comparison is then constructed by the original
Nat recursion, using left curry, prewhiskering and walking shift. The vertex
case reuses the qualified terminal evaluation. Composing with the walking
observer gives the geometric-to-native coefficient; whole component paths
recover the original decoder at every internal degree.

The original encoder and checked inverse laws supply actual inverse data to
the selected strict-forward core. Its raw coefficient component computes to
the original encoder. The checked comparisons are complete functors
on Cart(A,B), with fixed-F squares obtained by evaluation. Canonical classifier
views retain their existing proof-time boundary; no new runtime erasure is
introduced.

Writing G_n and N_n for the geometric and native level coefficients, the
construction supplies, at every internal n:

```text
D_n : StrictTransfor(Cat_cart, Cat_cart, G_n, N_n)
E_n : StrictTransfor(Cat_cart, Cat_cart, N_n, G_n)
```

Their components are the original whole decoder/encoder. The inverse data
retain those actual maps. The naturality comparisons have domain Cart(A,B);
they do not assert naturality for arbitrary lax coefficient transformations.

## Validation and continuation

The 400-input construction scope passes in 663.767s / 1,358,328 KiB at
1200s/2GiB, receipt `20261114T044116Z-c1c05383df8d4088b616f15107104c4c`.
All 389 parent inputs and the original native higher-cell normal form are
unchanged. The parent import takes 662.15s; importing the new construction
and its consumers takes 0.89s. Thus the cumulative run time is mostly the
retained parent scope, not this coefficient recursion.

There are 15 additional overlap warnings: 13 at walking iteration and two
at the left-curry capped unit projection. The final consumer passes the
whole/capped projection and independent fixed-F checks, then initially fails
at the unit proof with `Cat_cart` versus `Cat_cat` (648.205s / 1,370,568 KiB,
receipt `20261114T050406Z-7fee7dc740874cc8be0034b42cca339e`). The failed source
is retained as `projection_controls_before_reading.lpfragment`. The correction
reads the functor identity through the existing `Cat_cart_include`, following
the existing Cartesian-valued composition proof. The corrected 401-input scope
passes in 422.803s / 1,353,964 KiB, receipt
`20261114T051653Z-3cab3767b0604f609061d5196f91ffe5`. All 400 construction inputs,
the complete warning inventory and the native higher-cell normal form remain
unchanged. Parent import takes 422.37s; the added consumer is below the
0.5-second command-reporting threshold.
Warnings and subject reduction remain enabled, with serial execution, file
limits and no-swap containment; no new runtime unit fold is introduced.

These are non-library audit sources. The replayer reconstructs an ignored
package from pinned parent inputs; no production source or registry entry is
changed. Production promotion still requires its owning integration gates.

Replay the final scope with `python3 replay.py` from this directory, or use
`--assemble-only` to verify the exact sources without invoking the checker.
The `construction-qualification` mode retains the original 400-input pass;
`unit-before-reading` reproduces the initial proof-type failure. The latter
fails at the recorded Cat_cart/Cat_cat boundary, not at a nerve inverse.

Next assemble the native/geometric coefficients in
Cart(Op(SemiCubePlus),Cat_cart), following the existing simplicial family and
comparison owners. Its evaluation must recover these original level maps
and complete parameter-Hom actions. Then use the selected strict-forward
inverse core with the already checked fixed-C inverse data. Whole indexed
cubical coefficient assembly, remaining raw-action diagnostics, required
degeneracies and production/frontend integration remain open.
