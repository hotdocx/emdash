# Whole represented-frame base change

Status: qualified non-library whole comparison, including the exact native
frame maps. The final higher-cell reconstruction remains open.
Parent: [actual mapped-unit assembly](../native_reconstruction_assembly/README.md).

## Construction and result

For F : K → C, x,y : C, k : K and v : y → F[k], the existing represented
Sigma frame is a whole functor

```
Frame_F(x,y;k,v) : Hom_C(x,y) → Σ_K hom_(F,x).
```

Write B_F,x for the existing `sigma_pullback_total_func F (hom_id x)`.
The derived comparison is

```
B_F,x ∘ Frame_F(x,y;k,v) ≐ Frame_id(x,y;F[k],v).
```

The proof starts with the existing `sigma_pullback_coeff_transf F`, whose
Cartesian parameter profile already supplies strict naturality. Prewhiskering
it by `hom_int(id_C)` gives a whole transformation between the two represented
Sigma diagrams. Its components compute to the original base-change functors.
Evaluating its whole Hom naturality and the Hom action of a composite gives
the displayed equation. No additional family assumption is introduced.

The earlier crossed-duality evaluation comparison then gives, with O denoting
**total** duality and N_F the actual negative frame,

```
O(B_F,x) ∘ N_F(x,y;k,v) ≐ N_id(x,y;F[k],v).
```

These are comparisons of complete functors, not only their object values.
The positive scope passes in **95.672s / 374,916 KiB**; the negative scope
passes in **97.370s / 376,384 KiB**.

## Exact native application

`build_native.py` extracts the source and target frame maps from the pinned
original reconstruction normal form. It checks their common final
reindexing map and their represented Hom/evaluation parameters. The native
proof precomposes the generic comparison by that same map. The two maps in
its conclusion are the original extracted expressions, not replacement
encoders or independently chosen examples.

The complete native application passes with subject reduction in
**176.605s / 1,014,948 KiB**, with 73 inputs, receipt
`20261115T053343Z-3b793a90356945088a5ad02a7e97c6a1`.
The large generated fragment is a diagnostic reference to original data;
it is not a new operational representation or a production source.

## Elaboration boundary

Direct proof specialization failed at endpoint alignment, even though the
two evaluation composites compute to identical printed normal forms.
The observer diagnostic separately checks the evaluator agreement in
Lambdapi. Deriving the composite-evaluation theorem at an arbitrary diagram
first, then normalizing the specialized **proof goal** with Lambdapi's
`simplify` tactic, lets the existing theorem apply. The same treatment closes
the base-change and negative comparisons.

This changes proof elaboration only. There is no new kernel primitive,
rewrite, unification rule, runtime fold, operational cast or equality-proof
argument. `direct-before` and `curve-before` retain the failed checked
presentations. Other intermediate failures are inventoried by immutable
receipt and input hash in `attempts.json`.

## Remaining consumer

The original reconstruction still needs the endpoint comparison H[t] ≐ Z
inside its precomposition expression, followed by the already-qualified
Sigma-action and mapped-unit comparisons. This audit proves the whole frame
base-change equation needed there; it does **not** yet prove H[t] ≐ Z or the
final readback. Do not cancel the unit factor before those endpoint types
agree, and do not discharge the independent readback using supplied native
arrow eta.

The next step is to consume this whole comparison through the existing
precomposition intertwiner, retaining the actual transported tail. Any
necessary proof-time view must be derived from these whole maps, retain all
parameters and be qualified at its owner. Degeneracies and production/frontend
integration remain separate unfinished gates.

## Evidence and replay

`verification.json` pins every selected source, inherited input, checker,
resource profile and expected outcome. All core and inherited implementation
bytes are unchanged. The native warning categories, locations, term heads and
rule families match the parent exactly: 2,219 critical-pair reports and 178
pattern reports, with no parser issues. This is not a confluence claim.
Carry the unchanged parent 518-input qualification; proof additions do not
justify repeating that aggregate.

```
python3 replay.py --assemble-only
python3 replay.py
python3 replay.py --mode positive
python3 replay.py --mode negative
python3 replay.py --mode observer-diagnostic
```

The two `*-before` modes intentionally fail at their recorded boundaries.
Generic scopes retain the measured 180-second/2-GiB profile; the native scope
uses 450 seconds/2 GiB. Subject reduction, serial execution, no swap and the
64-MiB file cap remain enabled. Defaults are unchanged.
