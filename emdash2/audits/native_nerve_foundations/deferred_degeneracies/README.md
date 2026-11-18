# Deferred cubical identity insertion

Date: 2026-11-18
Status: preserved experiment with a failed whole-file check. Outside the production library and its positive test groups.

[The original source](identity_seed.lpfragment) is byte-identical to the
November 17 experiment (SHA-256 `93706eb5c9f1e81010ad853a217dcacf7cdfcf50df41b6ff81c3b7aefd8f8448`).
It builds a whole native identity insertion from the graph of the identity
transformation and specializes it to a variable cube dimension. The checker
accepted the definitions and both whole endpoint laws before stopping at
lines 95–96, which ask for the object value `x ↦ cubical_edge(x,x,idₓ)`.
Whether explicit carrier arguments suffice is open. The negative control and
recursive rightmost-coordinate geometric projection appear *after* the failure
and were never reached. The [earlier geometric law](../geometric_first_faces_review.md)
uses the first tensor coordinate. The [existing face comparison](../../../emdash3_2_native_geometric_face_words.lp)
places the native outer coordinate on the right.

Run `20261117T205332Z-c1d865a0e4584552b8c8cefc5e8153ed` failed on that
assertion in 265.525 s at 2 GiB / 300 s with subject reduction. Its 165 inputs
included 31 compiled dependency objects. A fresh source checkout can have a
different import cost. The production source revision for recovery is
`f9a8ddb8c83fbd4d6be69a1f7237c64d2904041a`.

When this investigation resumes, copy the fragment into a fresh ignored
probe directory as `identity_seed.lp` and use `emdash2/scripts/run_lambdapi.py`
with the pinned batch checker, `OCAMLRUNPARAM=o=20,v=1024`, warnings enabled,
`--too-long=0.5` in `EMDASH_LAMBDAPI_FLAGS`, and `--timeout-ms 300000`.
Preserve the original assertion when diagnosing it. Higher action, all
coordinates, the index relations and the native/geometric comparison remain
open. The [main handoff](../../../../docs/EMDASH_FOUNDATIONS_MAIN_HANDOFF.md)
locates the other deferred work.
