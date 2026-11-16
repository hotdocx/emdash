# Whole negative-index template and relative-arrow construction

Date: 2026-11-16
Status: non-library qualification; generic whole maps are constructed, native specialization and intrinsic naturality readback remain open
Parent: [represented-frame action](../represented_frame_action/README.md), selected copied core `5cbcefe6347197fbfba4dad0d7723c56024e0959576f608da1dd62cc838cec91`
Plan: [native nerve adaptation](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## What is constructed

For strict F,G:J→D and an existing conventional lax transformation χ:F⇒G,
`native_negative_index_from_transf` is a **defined whole displayed map**:

```text
Uχ(t) : Hom_O(J)(t,−) ⇒ Hom_O(D)(G[t], O(F)[−]).
```

It is `tapp1_at_transf` of `TotalOp_transf(χ)`. Its whole h-component is the
total dual of the existing post/left endpoint functor. Its object computation
is δ ↦ G[δ] ∘ χ[h], for δ:h→t. The identity transformation recovers the
ordinary Hom action. A general χ is not identified with an identity.
This is a template: χ is still an input here, and the required native U_t
has **not** been obtained merely by declaring such an input.

For F:A→D and G:B→D, the second construction uses the existing two-sided
Hom total, with objects (a,b,h:F[a]→G[b]). It defines a whole functor

```text
I(F,G) : Rel(F,G) → LaxArrow(D).
```

The body uses only existing Cartesian Sigma base change, strict Sigma maps
and total duality. No new category primitive or equivalence is introduced.
Its runtime observations are

```text
I[a,b,h] = lax_edge(F[a],G[b],h)
I[p,q,θ] = lax_square(F[p],G[q],θ).
```

The filler θ:G[q]∘h₀⇒h₁∘F[p] is arbitrary, including noninvertible cells.
The actual inclusion preserves identity at runtime; its theorem is also a
specialization of the existing `fapp1_id_path`.

Prewhiskering the existing native universal transformation by I constructs
an actual whole transformation

```text
χ_rel : src_D ∘ I ⇒ tgt_D ∘ I,
χ_rel[a,b,h] = h.
```

This comparison is constructed, not supplied. There are no equality-proof
arguments in these operations. The proof-only unit theorem is an observation
of the actual map, not data carried by its constructor.

## Exact unfinished boundary

The direct assertion that the intrinsic naturality of χ_rel at (p,q,θ)
returns θ fails **while comparing its endpoint types**, before comparing the
cell values. The inspection records both boundary normal forms and the
extracted `fdapp1_int_cell`. The right boundary is already h₁∘F[p]; the left
boundary retains a source-side unit image through expanded Sigma factors.
A separate check establishes that I[id] itself does reduce correctly. Thus
it would be inaccurate to report that I fails to preserve identities.

The generic reference for prewhiskering is also formed as a whole
transformation: prewhisker ε's existing extracted comparison at H[g] by the
whole functor H₁(X,Y). No comparison cell is supplied. Admitting this reference
at the intrinsic extractor's exact whole endpoints still fails. The two
remaining comparisons concern:

1. strict H compatibility with represented postcomposition, under the
   off-diagonal action of ε;
2. postcomposition by G[H[g]] versus postcomposition along G∘H at g.

The first is a whole composite comparison; a point equation alone is not its
replacement. The reference has **not** been installed as an intrinsic
computation rule. No core source or rewrite/unification rule changes in this
tranche. Inspect existing whole comparison owners before adding any derived
projection; if a structural law is selected, label it explicitly and qualify
both whole and component computation.

There is a separate native specialization obligation. For q,r in the native
arrow category, one possible bridge is between O(Hom(q,r)) and the relative
Hom total of the two endpoint composition functors in O(Hom_C(x,y₂)). This
whole bridge is only a candidate, not a checked identification. The template
and relative inclusion therefore do not close native U_t or original
higher-cell reconstruction.

## Evidence and replay

The selected 14-input scope passes in **378.874s / 327,016 KiB**, with
unchanged warnings (2,109 critical-pair reports and 176 pattern suggestions).
The slower total time is recorded; the limit remains target-specific.
`verification.json` pins the exact input closures, receipts, checker, resource
settings and expected outcomes. `warning_review.json` compares the selected
qualification against the unchanged comparison baseline and carries the
577-input coupled evidence for shared sources. The current tranche changes
no shared core or library source.

```bash
python3 emdash2/audits/native_nerve_foundations/negative_index_action/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/negative_index_action/replay.py
python3 emdash2/audits/native_nerve_foundations/negative_index_action/replay.py --mode naturality-before
python3 emdash2/audits/native_nerve_foundations/negative_index_action/replay.py --mode prewhisker-before
```

The two `*-before` modes intentionally reproduce failures and return a
nonzero checker exit. The default scope retains whole-map formation, object
and arbitrary-square computation, units, represented-identity component
extraction, and a typed changed-filler rejection. Every replay is serial,
subject-reduction enabled, 450 seconds / 2 GiB, file limit 64 MiB, with
`OCAMLRUNPARAM=o=20,v=1024`; no normal resource defaults are changed.
The time allowance carries the measured 100–260-second import scopes.

Whole cubical and augmented semisimplicial indexed coefficient packages remain
qualified relative to their selected interfaces. Original higher-cell
reconstruction, native negative-index action, required degeneracies and
production/frontend integration remain open.
