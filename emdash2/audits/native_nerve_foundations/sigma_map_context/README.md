# Sigma action at the represented endpoint

Status: qualified non-library generic and exact-native whole action, evaluation and guard comparisons.
Parent: [represented fibre precomposition](../fibre_precomposition/README.md).

The parent proves that the native represented precomposition endpoint equals
its expected incoming pair. Here the first consumer is an arbitrary Sigma
map from that incoming family to an arbitrary admitted target family. Its
pair presentation initially fails type admission at both the endpoint and
its mapped image (228.456s). A derived endpoint view removes the first
obligation (233.707s). A guarded proof-time form of the existing Sigma-map
object beta removes the second, without changing runtime rules.

The whole comparison then exposes the actual negative Sigma map obtained
from the intrinsic Homd action. The pinned checker normalizes terms before
trying custom unification rules, so a same-head comparison cannot see the
constructor-side first-Hom head after its beta step. The new whole view is
keyed on the existing intrinsic displayed-action head, retaining every input
and checking the complete negative-total map against the original
constructor-visible whole action. No new primitive or structural axiom is
introduced, and no operational map carries a proof argument.
This does not add generic equality reflection. The views are guarded
instances of the existing constructor equations, with all family, endpoint,
map and higher-leg data retained.

That whole functor comparison and the independently derived mapped-endpoint
proof pass in 234.687s. Controls reject a general total object being treated
as a supplied pair and a changed displayed map. The family and displayed map
remain general within their existing admitted interfaces; this does not
impose strict naturality on arbitrary displayed maps.

Evaluation on the canonical transport arrow passes with the guard controls
in 235.032s / 1,036,428 KiB (82 inputs). The changed higher comparison leg is
first typed, then rejected as equal to the specified action. Changed higher
input, an arbitrary incoming tail, arbitrary total object and changed
displayed map are also rejected.

The transport reference deliberately uses the existing constructor's `Hom`
result classifier. Its earlier direct `Obj(Hom_cat …)` annotation failed
during endpoint inference (232.843s), before evaluating the mapped action.
The `Hom` ascription admits that same arrow without a cast, new primitive or
new computation. This is a local annotation choice, not a global change to
Hom classifiers or the rewrite SOP.

The exact native specialization passes in 255.082s. It extracts the actual
source object, target family and displayed map from the pinned original
normal form, checks the source family as a whole family, and applies the
generic whole comparison. The 148,031-byte source is diagnostic authoring,
not a new operational encoding. `build_native.py` verifies its origin and
also emits the derived evaluation at an arbitrary native arrow.

The 518-input coupled scope passes in 623.247s / 1,422,000 KiB. It preserves
all 506 parent files (only the copied core changes), the higher Omega
observation, the retained composition normal form and the mapped warning
inventory: 3,074 critical-pair reports and 181 pattern reports. This is
interaction evidence, not a confluence claim. The original full
moving-higher-cell reconstruction remains open: use the whole comparison on
the retained actual arrow, map it through the existing pullback Hom action, and combine
it with the independently checked mapped-identity comparison. Do not replace
the original reconstruction obligation with one of these local consumers.

The source/target-pair requirements remain proof-time conditions. This is
not arbitrary Sigma eta, a rule changing category variance, or an inference
of whole equality from object observations. Production sources are unchanged.

`verification.json` records the source-pinned stages and receipts.
`incidents.json` separately excludes an interrupted malformed consumer and
a diagnostic lambda-syntax failure; neither is mathematical evidence.
The normal-form diagnostic was corrected to individual typed binders.
Subsequent generated files are syntax-checked with the pinned parser under
the normal resource guard before their full check.

Replay with `python3 replay.py --assemble-only` to verify the selected source
assembly, or omit that flag for the bounded check. Formal stages use the
pinned checker, subject reduction, serial execution, no swap and a 64 MiB
file cap. Focused consumers retain 450 seconds / 2 GiB; the cumulative scope
uses 1,200 seconds / 2 GiB. Core-only normalization uses 180 seconds / 2 GiB.
The repository defaults and production owners are unchanged.

The unchanged original reconstruction was replayed on the final candidate:
`native_sigma_endpoint_raw_current.lp` still fails in 252.349s. Its 4,617-byte
normal form is unchanged from the parent and is recorded by hash in the raw
replay mode. The new native whole/action comparisons must be used in the proof together with the earlier
mapped-identity comparison. Their passing tests are not substituted for that
remaining equation.
