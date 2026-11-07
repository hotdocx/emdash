# Derived shape naturality and coordinate order

Date: 2026-11-07
Status: qualified whole shape/coevaluation, walking suffix laws and all-degree factorization; full face comparison remains open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [all-code geometric action](../geometric_composition/README.md)

## Whole shape reindexing without another core view

The [reindexing proof](reindex.lpfragment) derives the previously proposed
whole evaluator shape-naturality law. It does not install the historical
`evaluation_shape_naturality.lpfragment` unifier. Direct typed reflexivity
still fails at that comparison, and remains an explicit negative control.

Write L(A,B)=Functor_cat(A,B), G(A,B)=Functor_oplax_cat(A,B), and S_L/S_G
for the existing two whole-family exchange operations. The active source
already computes both double exchanges. Ordinary precomposition gives

```text
S_G(D ∘ F) ≐ pre_L(F) ∘ S_G(D).
```

Reflecting this equation through the actual opposite-profile exchange gives

```text
S_L(D) ∘ F ≐ S_L(pre_L(F) ∘ D).
```

Taking D to be the identity family gives the whole evaluator law. This is a
comparison of whole directed families, not an inference from their object
values. Reflection takes proof data only; no operational map receives an
equality argument. An unrelated F is rejected by the consumer.

The equalities concern full parameter functors D and retain their higher
action. They do not identify this result with an inverse for the separately
constructed internal mixed-exchange functor, or with the still-needed whole
left-curry parameter comparison.

## Whole left coevaluation

The [coevaluation proof](coevaluation.lpfragment) first derives the other
exchange target-profile law using the already selected evaluator target law
and double exchange. It then forgets only the explicit profile presentation
in the proved right-coevaluation square and applies the derived shape laws.
For the actual right tensor map A⊗F, this yields the whole B-family equation

```text
post_G(A⊗F) ∘ left_coev(A,B) ≐ left_coev(A,D) ∘ F.
```

The existing left coevaluation and tensor maps are unchanged. No evaluator
shape view, face-specific equation, tensor law or new inverse is assumed.
The inherited right-closure target-naturality and evaluator target contracts
retain their previously recorded status.

## Walking coordinate bookkeeping

The [suffix construction](walking_suffixes.lpfragment) iterates existing
fixed oplax postcomposition and uses the actual shift maps between repeated
walking-Hom presentations. Indexed word induction compares appending L, R or
* with the corresponding coefficient evaluation or shift operation. These
are whole-functor equations with the original word retained, not identifications
of the two category presentations. The retained-coordinate and changed-endpoint
controls pass.

The **223-input coupled scope passes in 404.049s / 1,630,360 KiB**, receipt
`20261107T120245Z-f7ad7ff7701d44d194de6c96f0a565d8`. Warning categories,
families, heads and locations match the 220-input geometric composition scope
exactly. The native Ω normal form and earlier inverse/action consumers remain.
New proof commands stay below the 0.5s reporting threshold apart from imports.

## Actual all-degree factorization

The [factorization](factorization.lpfragment) defines Rₙ from actual terminal
evaluation at zero and the existing positive closure recursion, then proves

```text
geometric_decodeₙ ≐ walking_decodeₙ ∘ Rₙ.
```

`GeometricWalkingFaceLaw` states the precise remaining comparison:

```text
walking_face(f) ∘ Rₙ ≐ Rₚ ∘ geometric_face(f).
```

That last declaration defines a type only; no inhabitant or comparison law
is supplied. The map and factorization pass a separate 194-input check in
417.983s / 1,607,024 KiB, receipt
`20261107T121847Z-d06c17dce5b249759c201de1a9094d2b`. The narrower scope has
2,932 critical-pair reports and 181 replaceable patterns, with no new warning
category/family/head relative to the coupled scope. Its four fewer reports
are not interpreted as a confluence improvement.

## Qualification and next consumer

The 13-input shape proof passes in 194.323s / 470,200 KiB at 450s/2GiB,
receipt `20261107T112402Z-c59b53a3da5e4588aefd5c404cbe8c9c`.
The 222-input coevaluation scope passes in 402.285s / 1,606,152 KiB at the
existing 1200s/4GiB profile, receipt
`20261107T114809Z-2f04e47ae30846f389027ab084aa4163`.
Both retain subject reduction, warnings, serial execution, file limits,
no swap and `o=20,v=1024`. Production sources are unchanged.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode walking-suffix-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode walking-suffix-integration
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-walking-factorization
```

The [manifest](../verification.json) also retains `shape-reindex-derived`
and `left-coevaluation-integration` at their exact snapshots. Recent green
coupled evidence is carried forward for unchanged boundaries; the additional
factorization check is not relabelled as a combined 224-input run.

The next consumer is whole left-curry compatibility with geometric
reindexing and coefficient maps. Writing L for the actual left curry, the
required source equation has the form

```text
L(A,B,C) ∘ pre(A⊗F) ≐ pre(F) ∘ L(A,D,C),   F:B→D.
```

The corresponding coefficient equation compares postcomposition by h:C→D
before currying with postcomposition by post(h) after currying. These are
whole mapping-category equations. They feed the original recursive
geometric/walking comparison for every face word. A fixed-parameter closure
inverse or a component equation alone does not supply that whole parameter
law. Reuse existing generic coherence where it suffices; keep any genuinely
additional core contract explicit. Common-index comparison packaging,
simplicial coherence, degeneracies and final integration remain required.
