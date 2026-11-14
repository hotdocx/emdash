# Coefficient covariance of the augmented simplex comparisons

Status: qualified non-library coefficient comparison, 2026-11-13; whole indexed comparison assembly remains open.
Parent: [indexed coefficient maps](../coefficient_assembly/README.md).

The original encoder and decoder commute with the whole admitted coefficient
Hom Cart(A,B), at every internal vertex count.
The positive encoder is the existing recursive coefficient transformation.
The empty decoder is the existing terminal coefficient transformation; the
selected strict-forward inverse core reconstructs its original empty encoder.
Nat recursion then gives a whole encoder coefficient at every vertex count.

The original level decoders and their checked inverse laws supply actual
inverse data for this strict encoder coefficient. The existing Cartesian
inverse view recovers a whole decoder coefficient with those same components.
All applications of the pointwise inverse interface have a classified strict
forward transformation. Its whole laws remain the selected core assumptions;
this experiment adds no cancellation axiom or component extensionality.

Generic strict naturality derives two comparisons of complete functors on
Cart(A,B), not merely equalities at an individual F:A→B. Evaluation at F
then yields the usual encoder/decoder squares. No operational equality cast,
new rewrite/unification rule, or new structural constant is introduced.

The existing Cartesian inverse classifier has two different observations.
Its explicit `strict_transfor_underlying` view exposes the original inverse
component at runtime. Its canonical `strict_transfor` view has an existing
proof-time carrier comparison. The component comparison proof uses that
carrier path; it does not add a runtime rule for the canonical view. The
whole positive coefficient inverse is also compared with the original
recursive decoder by inverse uniqueness, preserving more than its fixed-C
components.

The first 251-input check
(`20261114T001429Z-cb23a9e66c8d4b99869713d794932226`) passed the full parent
and the generic naturality proof, then failed the assertion expecting the
canonical classifier view to reduce at runtime. It took 960.576 seconds;
the parent import took 948.92 seconds. The exact earlier fragments are
preserved with `_before` names. The corrected candidate uses the existing
raw view for runtime observations and retains the failed canonical reduction
as a negative control.

The second 253-input check
(`20261114T003225Z-8f6511044a014036bfb1e394fb3fa315`) passed those observations
and the all-dimensional encoder, then stopped at the inline decoder inverse
evidence with a `Cat_cat`/`Cat_cart` inference mismatch. It took 589.840
seconds, including a 588.96-second parent import. The exact inline version is
`decoder_after_raw_before.lpfragment`. The selected version isolates the inverse
evidence in a generic helper with explicit composition endpoints and retains
the same forward and inverse maps. Its six-input focused check passes in
176.413 seconds / 345,544 KiB with the 450s/2GiB profile
(`20261114T004535Z-1ab4b589f3614dd1b53e264a2ae5c595`). The corrected 254-input
integration passes as `20261114T004906Z-914d6f55b65046dd813f331d71dd54da`
in 567.530 seconds / 1,389,844 KiB with the unchanged 1200s/2GiB cumulative
profile. The parent import takes 566.33 seconds; the new proof/consumer import
is below the 0.5-second reporting threshold. All 244 parent inputs and the
retained higher-data normal form Ω are unchanged.

The indexed comparison across the entire face index is a subsequent assembly
obligation: this scope does not infer equality of whole transformations from
component equality. The exact warning inventory matches the parent: 2,954
critical-pair reports / 181 replaceable patterns, with no parser issues. The
[warning review](warning_review.json) records this without claiming confluence.
The measured parent scope justifies 1200s/2GiB with the existing serial/no-swap,
subject-reduction, warning and file-limit safeguards.

The next whole owner to qualify has the proposed type

```text
D : StrictTransfor Cat_cart NativeNerveCartesianFamily_cat
      geometric_nerve_coefficient_func native_nerve_coefficient_func
D[C] = native_simplex_decode_cart C.
```

Internalizing this owner would be a declared coherent construction, not a
consequence of component extensionality. Its parameter and index observations
must agree with the independently checked maps. Once that forward owner is
qualified, covariance of the retained whole inverse can use the existing
inverse-square theorem or the selected strict-forward inverse assembly; it
does not need an additional inverse-naturality axiom. This owner is not yet
implemented or qualified by the present scope.

The [verification record](verification.json) pins the source, parent mode,
checker and exact input snapshots. The [replayer](replay.py) supports the
qualified scope, the focused helper, and both failed source versions:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/comparison_coefficients/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/comparison_coefficients/replay.py
python3 emdash2/audits/native_nerve_foundations/simplex_core/comparison_coefficients/replay.py --mode inverse-data
python3 emdash2/audits/native_nerve_foundations/simplex_core/comparison_coefficients/replay.py --mode before-runtime-view
python3 emdash2/audits/native_nerve_foundations/simplex_core/comparison_coefficients/replay.py --mode before-explicit-inverse-data
```
