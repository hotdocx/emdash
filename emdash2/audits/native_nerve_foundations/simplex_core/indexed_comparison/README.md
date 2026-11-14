# Whole indexed simplex comparison across coefficients

Status: qualified non-library whole indexed coefficient comparison, 2026-11-13; production integration remains open.
Parent: [degreewise whole coefficient comparison](../comparison_coefficients/README.md).

The preceding scope proves covariance of the original level encoder and
decoder on the complete Cart(A,B) parameter category at every internal vertex
count. This scope assembles the corresponding whole indexed comparison.

## Construction boundary

The coefficient decoder is a declared coherent internalization:

```text
D : StrictTransfor Cat_cart Cart(Op(SemiDeltaPlus), Cat_cart)
      geometric_nerve_coefficient_func native_nerve_coefficient_func
D[C] = native_simplex_decode_cart C.
```

This is one new structural owner with component, whole-Hom and capped-Hom
projections. It is not inferred from component extensionality. Its actual
parameter action is postcomposition by D[B] after the existing geometric
coefficient Hom action. Both evaluation orders retain that same Hom cut.
No nerve inverse law or inverse-naturality axiom is declared here.

Before declaring D, generic strict functor laws evaluate both whole parameter
boundaries at an arbitrary index object. The complete parameter-Hom results
agree with the original degreewise maps and their already proved covariance.
These observations retain higher parameter cells, not just an individual F.
The Cartesian parameter profile is unchanged; arbitrary ambient lax
transformations are not implicitly admitted.

## Derived inverse package and original maps

The selected strict-forward inverse core applies to D with the existing
fixed-C whole inverse evidence in the Cartesian family category. It gives a
whole coefficient inverse and isomorphism package. Its whole laws remain the
selected generic core assumptions. The explicit underlying view of each
inverse component is the original whole indexed encoder; the canonical
classified view has the existing proof-time carrier comparison.

The original decoder's whole indexed covariance is read from D's strict
profile. The original encoder's whole indexed covariance is independently
obtained from that square and the retained fixed-C inverse data through the
generic inverse-square theorem. No equality paths are inputs to operational
nerve maps, and no proof-time comparison is promoted to a runtime identity.

## Qualification

The generic Hom-whiskering proof passes in 167.949s / 344,688 KiB with a
450s/2GiB profile (20261114T011439Z-b4a1723ecf04467fa413a502f8c1af8f).
Its parameterized evaluation extension passes in 196.958s / 349,116 KiB
(receipt 20261114T011912Z-014dc6fb4a6c47dd80d9c597e6b1ef3f). The full parent is retained
unchanged before the new owner. The first coupled run
(`20261114T013048Z-1d4c77eecb85488a957f52983b1c8c57`) typechecked both independent
boundaries, the whole decoder and inverse package, including the original
whole encoder readback. It then stopped in covariance at the missing direct
import of `native_postcomp_reading_path`. The exact source is retained as
`covariance_before_import.lpfragment`. The correction imports the existing
pre/post-Hom reading owners already emitted by the parent replay; it changes
no mathematics or computation rule. The first run took 775.673 seconds,
including a 773.88-second parent import.

The corrected 265-input qualification passes in 738.200s / 1,364,888 KiB
(receipt `20261114T014829Z-63c634a964804ee2b488836dbc54c981`). Its parent import
takes 736.27s; the new proof/consumer import is below the 0.5s reporting
threshold. All 254 parent inputs and the retained higher-data normal form Ω
are unchanged. The measured 1200s/2GiB cumulative profile preserves warnings,
subject reduction, serial execution, file limits and no-swap containment.

The warning inventory is 2,956 critical-pair reports / 181 replaceable
patterns, with no parser issues. Both new reports concern the coefficient
decoder's identity projection. The typed unit comparison and both Hom
projection orders pass; the [warning review](warning_review.json) records
their scope without claiming runtime confluence. The corrected scope matches
the complete warning inventory of the first run.

Cubical reuse, remaining raw-action diagnostics, required degeneracies and
production/frontend integration remain open. This qualified audit is
relative to the declared family/coefficient/decoder internalizations and
the selected universality/inverse core; it is not production promotion.

For the next cubical slice, production `CubicalArrow_cat(C)` is the alias
`LaxArrow_cat(C)`, which is already the object action of
`nerve_native_arrow_coeff`. Thus native level coefficients can reuse that
same whole arrow operation, while preserving the existing `CubicalLevel_cat`
Nat recursion and face order. The cubical selected package already exposes
`native_geometric_decode_cart`, `native_geometric_pointwise_inverse_data` and
`native_geometric_inverse_left`. The generic evaluation proofs and inverse
assembly above can be reused once the cubical whole coefficient actions are
qualified. This is a recovery pointer, not a claim that cubical covariance
has been implemented here.

The [verification record](verification.json) pins the exact source, parent
mode, inherited Hom-reading owners, checker and input snapshots. Replay:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/indexed_comparison/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/indexed_comparison/replay.py
python3 emdash2/audits/native_nerve_foundations/simplex_core/indexed_comparison/replay.py --mode hom-whiskering
python3 emdash2/audits/native_nerve_foundations/simplex_core/indexed_comparison/replay.py --mode parameter-evaluation
python3 emdash2/audits/native_nerve_foundations/simplex_core/indexed_comparison/replay.py --mode before-hom-import
```
