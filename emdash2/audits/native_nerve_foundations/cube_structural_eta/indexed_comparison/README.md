# Whole indexed cubical comparison across coefficients

Status: qualified non-library whole indexed coefficient comparison, 2026-11-14.
Parent: [whole cubical coefficient families](../coefficient_assembly/README.md).

The implementation follows the qualified [simplicial indexed comparison](../../simplex_core/indexed_comparison/README.md).
It first compares both complete parameter-Hom boundaries after actual degree
evaluation, using the checked cubical coefficient comparison. It then declares
the coherent coefficient decoder with projections to the original fixed-C
whole decoder and its actual postcomposition action. This internalization is
construction structure, not an inference of whole equality from components.

The selected strict-forward inverse core receives the original cubical
fixed-C inverse data. Its resulting coefficient encoder projects to the
retained whole indexed inverse and hence to every original level encoder.
The whole coefficient equivalence and isomorphism use the core's supplied
whole inverse laws. Covariance of the original indexed maps is derived using
the actual inclusion and the existing inverse-square proof.

No new nerve-specific inverse law, parameter naturality axiom for the inverse,
or pointwise extensionality is added. The generic Hom-whiskering and
square-image proof owners from the simplex work are reused unchanged. Source
hashes and exact identifier adaptation are retained in `authoring.json`.

## Evidence and replay

The complete 413-input scope passes with subject reduction and warnings in
406.014s / 1,381,664 KiB at the measured 1200s/2GiB profile, receipt
`20261114T052724Z-3693b681aec04f97a8c26ccf6589fabd`. All 401 parent inputs and
the original native higher-cell normal form remain unchanged. Importing the
parent takes 405.12s; family assembly adds about 0.40s and the comparison
consumer stays below the 0.5-second command-reporting threshold.

The 28 new overlap reports occur at the family projection ladders (26) and
coefficient-decoder unit (2). The [warning review](warning_review.json) records
typed unit/composition, whole/capped projection, higher-action, and actual
inverse consumers, plus rejected raw-lax-parameter and unrelated-map inputs.
Inferred slots remain minimal; no runtime identity fold or unification rule
is added. These checks do not establish global confluence.

`python3 replay.py --assemble-only` verifies the complete source reconstruction;
`python3 replay.py` runs the bounded combined scope. The replayer includes
the six family fragments and six comparison fragments and pins their qualified
parent. The family prefix is checked in this combined run, not a separately
claimed receipt.

Both cubical and augmented semisimplicial whole indexed coefficient packages
now have audit evidence on the admitted Cartesian parameter profile. These
packages remain relative to the declared construction interfaces and selected
generic inverse core. Independent raw-action diagnostics, required
degeneracies, production/frontend promotion and final integration remain open.
