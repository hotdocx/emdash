# Represented Sigma fibre comparison

Status: qualified non-library derived comparisons and exact native consumer,
2026-11-14. No kernel rule or operational interface changed.
Parent: [Sigma endpoint and higher evaluation review](../sigma_map_endpoint_review/README.md).

## Whole construction

For arbitrary W and q,r : Obj(W), write

```
E_q = Hom_W(q,−)
P_q = Σ E_q
I_r : Hom_W(q,r) → P_q
I_r(p) = (r,p).
```

I_r is the existing `sigma_intro_tapp0_func`, not a new constructor.
The positive map first sends p to the represented precomposition map
E_r → E_q, totalizes that map through `Sigma_coeff_func`, then evaluates it
at (r,id_r). The whole comparison proves that this composite is I_r.

Direct reflexivity fails (92.023s). The derived proof stages the existing
associativity, Cartesian-component and fixed-input precomposition-evaluation
comparisons. Evaluation at id_r then uses the existing postcomposition unit.
The complete whole-functor proof passes in 100.445s.

The negative map is the actual crossed evaluation/duality composite occurring
in the native source. Existing primitive duality/evaluation laws and staged
composition comparisons give

```
N_qr : O(Hom_W(q,r)) → O(P_q)
N_qr ≐ O(I_r),
```

where O is `TotalOp_cat`. This whole comparison passes in 95.273s. It uses
existing whole contracts; it is not inferred from agreement at objects.
There is no new Sigma eta, general coefficient declaration, or operational
equality-proof parameter.

## Exact native instance

The 62,922-byte map extracted from the retained explicit native normal form
is compared with N_qr at

```
W = LaxArrow_cat(C)
q = lax_edge(x,y,u)
r = lax_edge(x2,y2,v).
```

The map depends only on these objects and C. It contains none of the moving
square/cell parameters a,a2,b,b2,alpha,beta,A,theta. Consequently this is a
comparison of the actual whole map, not a reconstruction of one sampled cell.
The exact-map match and its fibre-inclusion comparison pass in 168.436s.

Independent controls compute the positive and negative object action to
(r,p), and check the exact native object action on an arbitrary square.
Different higher input expressions remain computationally distinguishable.
The complete new positive scope passes in **255.222s / 1,042,576 KiB**, receipt
`20261114T215033Z-06336a5dd97d40f099c8fe3354b6158e`. An earlier readback
assertion failed because its expected dependent pair lacked an explicit
family annotation; the corrected assertion is retained alongside that failure.

These results do **not** complete the raw moving-higher-cell reconstruction.
The next consumer must use the whole negative-map comparison in the actual
precomposition/Sigma action and connect it with the retained transport-unit
comparison. No claim that the entire raw expression normalizes to theta is
made here. Required degeneracies and production/frontend integration remain
open.

## Evidence and replay

All additions are derived definitions, proof terms and controls. The core and
shared implementation files are unchanged. The nearest native comparison and
this scope have identical warning locations, families and categories: 2,219
critical-pair reports and 178 pattern reports, with no parser issues. This is
not a confluence claim. The unchanged parent 494-input qualification is carried
forward; no unrelated aggregate is rerun for these additional proof consumers.

`verification.json` records exact inputs, profiles, receipts and expected
outcomes. `replay.py --assemble-only` verifies the complete new positive scope;
omit `--assemble-only` to run its bounded check. Other modes preserve the
failed reflexivity attempt and the assertion-inference failure.

`build_native.py` verifies the extracted reference against its pinned normal
form; `--log PATH` accepts an independently replayed log. The checked reference
is retained as a proof-only diagnostic, not an operational encoding, so normal
replay does not need that old log. `native_origin.json` records its provenance.
