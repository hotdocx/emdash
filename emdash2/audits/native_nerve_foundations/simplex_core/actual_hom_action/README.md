# Actual native higher-Hom action

Date: 2026-10-30
Status: constructors and native controls qualified; fixed-postcomposition continuation is linked below; native reconstruction remains open
Owner: [native implementation outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [source snapshots and receipts](verification.json)
Parent: [whole Sigma restriction](../sigma_restriction/README.md)

Current continuation: [whole section-weakening index and canonical PathOut cone](pathout_cone_index/README.md), after [recursive Sigma-introduction index](sigma_intro_index/README.md), after [recursive Sigma-section index](section_index/README.md), after [fixed-side native higher-filler action](native_filler_action/README.md), extending the selected [total-duality extraction review](total_duality_review/README.md), following [strict-input intrinsic index cell](strict_index_cell/README.md), following [whole strict-input index naturality](strict_index_naturality/README.md), following [whole target comparison and defined graph index](identity_graph_index/whole_target/README.md), following [canonical Sigma–Hom computation](identity_graph_index/README.md), following [generic intrinsic vertical composition](vertical_composition/README.md), following [defined section composition and its whole intrinsic/index action](section_composition/README.md), following [Cartesian duality projections and recovered normality prerequisites](duality_projection/README.md), following [fixed-postcomposition extraction](postcomp_extraction/README.md). The sections below retain the initial no-new-rule snapshot.

## Construction

The [actual family](family.lpfragment) starts from the existing Homd/Sigma
presentation of the native arrow category N(C). For edges q=(x,y,u) and
r=(x′,y′,v), it defines H by the runtime category computation

```text
Hom_N(C)(q,r) = Σ_(a : Hom_C(x,x′)) H[a].
```

H is the actual total-dual Homd family. It is not replaced by the earlier
canonical-family presentation, and no equality cast is used. The tail of
each existing native square is read by sigma_Snd. For two such squares s,t
with left boundaries a,a′, a moving boundary A:a⇒a′ gives

```text
M_A = Hom_(H[a′])(H[A](tail(s)), tail(t))
lift_A : M_A → Hom_(Hom_N(C)(q,r))(s,t).
```

The [fibre inclusion](fibre_intro.lpfragment) is the exact prefix of the
earlier generic Sigma-fibre construction, with its import changed to the
current Sigma owner. Its full provenance is recorded in verification.json.
Both projections of lift_A(θ) compute to A and θ. M_A retains the right
boundary and higher comparison in their actual native type; this tranche
does not claim a separate normalized (B,Γ) presentation.

Let G be the already constructed native graph of the original universal
transformation. Its [first and second Hom actions](graph_action.lpfragment)
are definitions using fapp1_func. Existing edge/square computation gives
G₂ the required endofunctor type, without a new endpoint rule. The composite
G₂∘lift_A is a whole functor. Its first projection computes to A, and the
[negative control](controls.lpfragment) rejects identification of outputs
on unrelated θ and ω.

## Exact remaining interaction

Neither of the following comparisons has been proved:

```text
G₂ ∘ lift_A ≐ lift_A
sigma_Snd(G₂(lift_A(θ))) ≐ θ.
```

The [whole attempt](whole_pending.lpfragment) and [tail attempt](tail_pending.lpfragment)
are retained as failures. The tail stops at fdapp1_int_cell applied to fixed
postcomposition by total_op_cart. Its original transformation and original
higher input remain present; the negative control does not establish their
desired computation.

The [generic comparison-image producer](postcomp_image.lpfragment) isolates
this owner independently. For ε:F⇒G between K→B and H:B→Cat_cart, it forms
the actual fixed-postcomposition transformation H⋆ε and the existing
extracted naturality cell

```text
λ_ε(p) : G[p] ∘ ε[x] ⇒ ε[y] ∘ F[p].
```

H's actual Hom action maps this to a strict transformation inside its
coefficient Hom; evaluating at u produces a well-typed comparison for
H⋆ε. This strictness comes from H's declared coefficient, not a restriction
on ε. The [no-new-rule comparison](postcomp_pending.lpfragment) with
fdapp1_int_cell(H⋆ε,p,u) fails. Consequently no such extraction law has been
installed, and no result about the native inverse follows yet.

The next scoped task is the fixed-postcomposition interaction at the
existing whole intrinsic-action/projection owners, followed by the actual
native consumer. Preserve the noninvertible comparison and investigate
identity/composition overlaps if a new rule is required. Do not add a rule
asserting the native inverse or infer whole reconstruction from readbacks.

## Qualification and replay

The combined 35-input scope passes in **43.580s / 217,608 KiB** with subject
reduction, receipt `20261030T005243Z-4c6e55c0b8104528b62835fe65ddd665`.
The native-only control also passes independently in 47.099s. The inherited
warning inventory is exactly unchanged from the parent native scope:
1,906 critical-pair reports, 178 replaceable patterns, identical locations,
term heads and rule families, and no parser issue. There are no new rewrite
or unification rules and no production edits.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode qualification --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode qualification
```

Modes whole-pending, tail-pending and postcomp-pending reproduce the recorded
unsolved equations; their checker failures are expected evidence, not passes.
Replay reuses the source-pinned parent assembly and verifies every dependency
hash. The 180s/2GiB profile retains serial execution, file limits and no swap;
it carries forward the parent's measured focused-scope allowance. The larger
139-input integration was not rerun for this rule-free definition tranche.

The native restriction equality, second walking inverse, positive cubical
closure cancellation, simplicial inverse/index laws and production promotion
remain open. These experiments refine the computational boundary without
settling the full mathematical/coherence qualification.
