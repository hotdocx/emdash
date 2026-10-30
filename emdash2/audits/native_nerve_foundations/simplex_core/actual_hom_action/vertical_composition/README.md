# Intrinsic naturality of vertical composition

Date: 2026-10-30
Status: selected in the isolated native continuation; higher graph-section reconstruction and production promotion remain open
Owner: [native implementation outline](../../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact sources, placement variants, receipts and warning comparison](../verification.json)
Parent: [qualified section composition](../section_composition/README.md)

Current continuation: [canonical Sigma–Hom computation and graph-index target boundary](../identity_graph_index/README.md). This audit retains its original evidence.

## Construction and computation

For ε:F⇒G, η:G⇒H and p:x→y, the defined cell is the ordinary pasting

```text
λ_(η∘ε)(p) = (η[y] ⋆ λ_ε(p)) ∘ (λ_η(p) ⋆ ε[x]).
```

Both cells on the right are extracted through the existing internal action.
The [defined body and its projection rule](owner.lpfragment) use the existing
composition Hom action and ordinary composition; no comparison is supplied
as an input. The rule computes the canonical identity specialization of
fdapp1_int_cell at tapp1_at_transf of a vertical composite. It retains both
original transformations and the base arrow. Other intrinsic action is not
identified with this canonical cell.

The two boundary comparisons are first [derived](boundary_proofs.lpfragment)
from the existing pre/right action and associativity. Their [direct
proof-time views](views.lpfragment) expose component and functor-action heads
on both sides and preserve the additional whiskering arrow. The proof terms
belong to the audit; no operational symbol carries them.

Composition's paired-identity action is also generalized from the former
Catd-only clause to its existing generic owner. Both identity components
remain guards. This makes the base-identity case compute, while the
[two noncollapse controls](composition_unit_noncollapse.lpfragment) reject
an arbitrary loop in either input. Both transformation-unit comparisons and
the base-identity runtime assertion are retained in [the unit reviewer](units.lpfragment).

The selected assembly starts from section-qualified. **It does not include
the specialized dual-composite cell rules or their coefficient-specific
endpoint views** from the preceding diagnostic. The native consumer now
uses the ordinary composition owner directly.

## Earlier diagnostic and placement findings

The preceding [endpoint failure](../dual_composition/endpoint_controls.lpfragment)
was caused by eager decomposition of the Hom shorthand while its coefficient
views differed. The [scoped trace](endpoint_trace.lpfragment) records that
behavior. The same comparisons and negative controls [pass with canonical
Obj(Hom_cat …) carriers](endpoint_canonical.lpfragment), receipt
`20261030T120733Z-238ace66cf724019871a649be28eb62c`. No category-identification
rule was added. Those coefficient views remain unselected in the new route.

Raw-pair, explicit-product and canonical-carrier body variants all reached
the two whiskering-boundary comparisons. The derived equations resolved
those boundaries. A broader matcher passed in 104.586s; the narrower matcher
retains actual component/action heads. The early owner placement then passed
in 171.501s, with 163.35s spent importing the core and command timings spread
across unrelated declarations after the early comparison rules.

The selected comparisons are beside their first intrinsic-composition
consumer. The late-placement unit scope took 30.299s and reached the one
runtime identity failure, subsequently repaired by the generic paired-unit
clause. These differing scopes are not an exact wall-time speedup benchmark.
All variants retain source hashes, outcomes and resource measurements.

## Qualification and remaining boundary

The final coupled scope passes with subject reduction: **183 inputs,
188.692s / 1,589,224 KiB**, receipt
`20261030T132951Z-76b3a954aca04540b9ea76a6d6c5c049`.
It includes the original native scope, the intrinsic comparison, both
transformation units, runtime base normality, the derived boundary proofs,
wrong-whiskering-arrow controls and paired-identity noncollapse.

Against the preceding 175-input scope, the warning inventory changes from
2,735 to 2,736 critical-pair reports. Replaceable patterns remain 181, with
no parsing issue. The added families concern the generic paired identity,
unit whiskering and Cartesian inclusion/composition; several former
specialized/unit overlaps disappear. The manifest maps locations back to
the baseline. The inferred-slot audit reports zero unreviewed candidates.
These checks do not establish full confluence or production qualification.

The unchanged higher native assertion **still fails**, receipt
`20261030T132528Z-62e584b7b363426fa58d2d755aa0e2c3`, in
60.066s / 741,444 KiB. Its one residual intrinsic cell is on the index arrow
of hom_identity_graph_sec, at the T(Cat_cart) coefficient. This is the
canonical lax graph section, not the strict displayed-map residual of the
older specialized route. Do not strengthen its profile.

The next task is its whole index/higher action through the existing section
and Sigma owners. The existing canonical action is the opposite of (g,id_g);
its higher computation must retain the original higher input. Native whole
restriction and the second walking inverse remain unproved.

The failed native run emitted a 57,699,836-byte log with a 53,230,723-character
expanded goal, inside the unchanged 64 MiB file cap. That output size remains
a diagnostic/usability concern. The canonical ignored log and the [compact
residual summary](native_residual_summary.json) are preserved; the expanded
goal is not copied into the tracked audit.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode vertical-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode vertical-native-pending --assemble-only
```

Omitting assemble-only executes the selected mode. The coupled scope uses
the existing 300s/2GiB allowance; focused experiments use 180s/2GiB. Serial
execution, subject reduction, file limits and no swap remain enabled. Modes
retain the failed body variants and earlier placements without selecting them.
Production sources, main, book and frontend pins are unchanged.
