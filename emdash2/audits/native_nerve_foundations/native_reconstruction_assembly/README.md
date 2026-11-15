# Native reconstruction: actual mapped-unit proof

Status: qualified non-library proof of the actual first factor; endpoint
agreement and complete reconstruction remain open. No core or existing
implementation bytes change.
Parent: [whole Sigma action](../sigma_map_context/README.md).

## What is proved

The original moving-cell readback has the shape

```
L ∘ R,
L = H₁(id_Post(t)),
M = H[t].
```

Both factors use the same actual H. Its target is the total dual of the
ambient composition category. The checked comparison identifies L with the
identity at M, using the existing transport-family identity comparison and
strict functor unit. The original target object Z has a separate presentation;
this proof does not assume M = Z or cancel the factor in that unqualified
context.

`native_recon_left_unit_path` now applies the earlier generic unit theorem
to the actual native map and object, rather than to an independently chosen
example. The 71-input focused scope passes in **202.584s / 1,052,784 KiB**,
receipt `20261115T035945Z-804c9fe0c2fa4ab5a69b518a1cd56b6a`.

## Value-preserving staging

Directly retyping the printed normal form exposed three inference-order
boundaries. The corrected source types each existing construction before
substituting the native composite/data:

- Pullback Hom: an opaque F keeps the two-factor represented-family comparison
  available before composition reassociates (generic check: 87.320s).
- Sigma tail: opaque F and p keep F[p] visible before it computes to the native
  side b. The body remains the existing Sigma arrow and total-duality object
  view (generic check: 87.914s).
- Identity image: the left-hand expression of the already-checked generic
  unit theorem is formed before its concrete total object unfolds.

These are defined audit references. They add no primitive, rewrite,
unification rule, strictness assumption, Sigma eta, operational cast or
operational equality-proof argument. The original map, precomposition
argument and first factor are retained.

The focused check also verifies, in Lambdapi, that the staged tail computes
to the original dependent pair and retains a changed filler. The normal-form
readbacks preserve the printed operations and free data modulo bound-variable
names. `compare_readbacks.py` checks only that restricted, domain-elided
printed syntax; it is diagnostic evidence, not a type or proof checker.
Lambdapi separately checks the declarations, constructor conversion and unit
proof. Before/staged source variants and their exact receipts are retained.

## Remaining equation

The same source reaches, but does not prove, the independent endpoint equation

```
H[t] ≐ Z.
```

The failure is now the actual base-change/precomposition comparison, not
formation of H, t or the unit image. Receipt
`20261115T033347Z-812369b026df4e609b27e089b29547da` records that boundary
(201.968s). It must be established before using the unit proof to finish the
original composition. The checked native Sigma-action comparison remains
available for the other factor. Do not replace the original higher-cell
readback by these local results or discharge it with the supplied native-arrow
eta.

For the next proof, inspect the existing whole
`native_precomp_intertwiner_path`, the represented Sigma evaluation comparison
and the higher Sigma-evaluation proof. The remaining equation asks base
change to preserve the represented precomposition action. Keep its whole
maps and actual cells; do not infer that comparison from matching objects.

## Evidence and replay

`verification.json` pins each stage, source set, checker, resource profile and
expected result. Canonical one-newline fragments retain their exact checked
bytes through the recorded replay suffixes. `build_reference.py` verifies
the source extraction;
its `--before`, `--hom-only` and `--tail-only` options preserve the earlier
inference failures. The explicit normal form itself checks in 246.728s.

Run `python3 replay.py --assemble-only` for exact source reconstruction, or
omit that flag for the bounded focused check. Generic scopes use 180 seconds
/ 2 GiB; native scopes use 450 seconds / 2 GiB, with subject reduction, serial
execution, no swap, a 64 MiB file cap and the recorded GC settings. Defaults
are unchanged.

Warning locations and families match the nearest native reference: 2,219
critical-pair and 178 pattern reports, with no parser issues. All shared
implementation bytes are unchanged. Carry the parent 518-input qualification;
there is no new core change requiring another aggregate. This is not a
confluence or production-promotion claim. Degeneracies and the parent goal's
integration obligations remain open.
