# Iterated-walking cube inverses from native-arrow η

Date: 2026-11-12
Last reviewed: 2026-11-14
Status: whole indexed coefficient comparison and inverse package qualified in audits; raw-action diagnostics, degeneracies and production integration remain open
Parent: [selected generic native-arrow interface](../simplex_core/actual_hom_action/structural_interface/README.md)
Plan: [native adaptation](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

Current checked boundary: [whole indexed coefficient comparison](indexed_comparison/README.md),
built on the [degreewise coefficient comparison](comparison_coefficients/README.md)
checkpoint `66531aed`. Both whole coefficient families, the retained decoder
and selected encoder, complete coefficient covariance, and actual whole inverse
data pass in the 413-input combined scope. The inverse uses the user-selected
strict-forward core, recorded in the [inverse-boundary review](inverse_assembly_review/README.md).
Family/decoder internalizations remain declared construction interfaces;
their derived comparisons and selected inverse laws retain that boundary.

The dated entries below retain their historical acceptance boundaries and
replay modes. Their former open/pending statements do not supersede the
current boundary above or the living plan. Independent raw higher-action
diagnostics, required degeneracies and production/frontend integration remain
open; these audit results are not production promotion.

Retained comparison construction, 2026-11-13: [comparison roots](comparison_roots/README.md).
The original level maps now have declared whole transformation owners with
component and Hom-action computation. Inverse components and complete Hom
cancellations are derived; whole inverse coherence remains open. The 253-input
scope passes, with four documented identity-overlap reports and a retained
bare-unit conversion boundary. Replay: `--mode comparison-root-integration`.

Retained whole-family continuation, 2026-11-13: [geometric whole family](whole_family/README.md).
Its structural owner and independent face observation are explicit; both
actual-family Hom comparisons are derived. The 248-input scope passes with
unchanged warnings and retained higher data. Comparison objects and their
whole inverse package remain open. Replay:
`--mode geometric-whole-family-integration`.

Independent review, 2026-11-13 UTC: [dispositions and corrected reconstruction](review_2026_11_12/README.md).
The selected continuation derives extensionality from actual PathLift eta.
Historical modes below retain their original pins; raw intrinsic-laxity
framing and whole comparison/inverse assembly remain open.

Current Hom-parameter continuation, 2026-11-12: [actual whole index-Hom actions](index_homs/README.md)
now satisfy both decoder and encoder comparisons at arbitrary index endpoints.
The native fapp1_func and independent geometric Hom action are retained.
Canonical lifted-code comparisons use existing PiFunext; actual-owner
comparisons additionally use one explicit generic discrete-source eta. The
246-input coupled scope preserves all parent sources and higher-data consumers.
Whole family/comparison assembly and inverse packaging remain open. Replay:
`--mode index-hom-integration`.

Retained all-word continuation, 2026-11-12: [first-axis and word comparisons](first_axis/README.md)
now derive geometric/native encoder and decoder compatibility for all existing
semicubical codes at arbitrary internal source/target dimensions, including
zero. Its explicit generic evaluation agreement is separate from the derived
axis and word laws. The 241-input scope also qualifies the generic fixed
postwhiskering component projection, retaining old inverse/face consumers and
native Ω. Whole common-index assembly and promotion remain open. Replay:
`--mode geometric-word-comparison-integration`.

Retained parameter continuation, 2026-11-12: [whole postcomposition parameters](postcomposition_parameters/README.md)
now support derived whole left-curry source/target laws and coefficient
naturality of the original geometric/walking map at every internal dimension.
The 235-input scope also qualifies a generic fixed-prewhiskering next-Hom
projection repair. Its two explicit constructor agreements and two runtime
projection clauses are separate from the proof-only initial inverse tranche
below. All-word compatibility is now qualified above; common-index assembly
and production integration remain open. Replay: `--mode postcomposition-parameters-integration`.

The initial inverse continuation keeps the existing internal Nat recursions
and derives their second round trip from the user-selected generic native-arrow η law. No new
primitive, runtime rewrite, unification rule, supplied operational inverse or
equality-proof argument is introduced.

Write Nₙ(C) = CubicalLevel_cat(C,n), W₀(C) = C, and
Wₙ₊₁(C) = Functor_oplax_cat(WalkingArrow_cat,Wₙ(C)). The retained maps are:

```text
Dₙ : Wₙ(C) → Nₙ(C)     nerve_walking_cube_decode
Eₙ : Nₙ(C) → Wₙ(C)     nerve_walking_cube_encode

Eₙ ∘ Dₙ ≐ id           existing nerve_walking_cube_retraction
Dₙ ∘ Eₙ ≐ id           new nerve_walking_cube_reconstruction
```

Here ≐ denotes a whole proof-time comparison, not a new runtime inverse cut.
At the successor step the new proof uses the existing whole oplax
postcomposition law, its induction hypothesis, and Observe ∘ Realize ≐ id.
That last law is qualified relative to declared generic native-arrow η; the
proof does not establish η from the earlier smaller Sigma/Homd basis.
The induction hypothesis occurs only in the proof construction. Neither map
receives it.

`nerve_walking_cube_iso` and `nerve_walking_cube_omega_along` retain these
actual decoder/encoder maps. Their projections compute to the original maps
at arbitrary internal n. The family reconstruction theorem applies to whole
H : K → Nₙ(C), including its K-action. It does not identify H with an unrelated
parameter diagram J.

## Source reuse and validation scope

The replay overlays the selected structural-interface assembly. It reuses:

- the original curried-square and arbitrary-dimensional maps;
- the original whole postcomposition law and first-round-trip proof;
- the original family retraction and concrete tensor-square round trip;
- the existing graph whole/capped action and changed-higher-input controls.

Only imports are adjusted where the original observer/realization source was
split into current owners. The retained tensor-coordinate declarations are
an exact suffix of walking_observer.lp, with explicit imports of those owners.
The audit does not revive the eager whole graph-Hom expansion. The copied
core and all operational encoder/decoder bodies remain unchanged.

The `construction` scope contains 52 inputs; `integration` contains 57. The
parent's unchanged 296-input qualification remains at its original receipt;
this proof-only extension does not rerun that larger aggregate for reassurance.
Source pins and the exact replay/checker settings live in
[verification.json](verification.json).

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode integration
```

## Qualification

Both scopes pass with subject reduction, warnings, serial execution, the
64MiB file cap, no swap and `OCAMLRUNPARAM=o=20,v=1024`. The explicit limit is
450s/2GiB; no default or memory ceiling was changed.

| Scope | Result | Time | Peak receipt RSS | Receipt |
| --- | --- | --- | --- | --- |
| Construction, 52 inputs | Passed | 334.478s | 1,177,616 KiB | `20261106T221552Z-9b198bff5dee431a9be435e1fef90e96` |
| Coupled consumers, 57 inputs | Passed | 335.206s | 1,180,680 KiB | `20261106T222139Z-4ea06d9671384eb0af81caab79d68a91` |

The first 300s attempt timed out during unchanged graph/diagram imports,
before the induction (`20261106T221043Z-da7dca49b5b344d4885615b04bc88047`).
The identical source then passed at the already measured 450s import allowance.
No new induction command crossed the 0.5s timing threshold; the reported
334.14s require time is the accumulated dependency check, not the induction.

Both passing scopes report 2,534 critical pairs and 181 replaceable patterns,
with identical rule-family and term-head inventories and no parser issues.
There are no new family kinds relative to the larger structural parent;
the lower count reflects a smaller imported scope, not a confluence result.
All 44 shared construction inputs are byte-identical to that selected parent.
The independent arbitrary-Ω query still returns Ω before eta is declared;
the replay verifies that exact normal form. The strict LHS advisory audit
finds zero new clauses, and manual review confirms definitions/proofs only.

## Current selected continuation

The [derived shape/coevaluation and walking suffix comparisons](shape_naturality/README.md)
prepare the all-word geometric/native comparison without adding the earlier
proposed evaluator-shape view. The 223-input coupled scope retains the actual
maps and higher data. Whole left-curry parameter compatibility and the final
common-index comparison remain open.

The [all-code geometric composition continuation](geometric_composition/README.md)
now derives identity/composition for the independent geometric action on all
existing cubical face codes, including actual index-Hom unit/composition.
Use `--mode geometric-composition-integration` for the 220-input coupled scope.
The proof includes zero cases and reversal/substitution; it adds definitions
and proofs only. All-word geometric/native compatibility and whole common-index
comparison packaging remain open.

The [generic normalization repair and right-tensor composition](tensor_composition/README.md)
now resolve the earlier profile-composition failure. Use
`--mode tensor-composition-integration` for the 210-input coupled scope. It
adds a generic accumulation completion and the whole canonical admission-beta
view, retaining the actual tensor maps, directed higher readbacks and earlier
nerve consumers. General geometric face-word composition and whole common-index
packaging remain open; no tensor composition axiom is supplied.

The [geometric identity continuation](tensor_coherence/README.md) derives
whole identity of the independent shape and restriction maps at every
internal dimension. Use `--mode geometric-identity-integration` for the
204-input coupled scope. It explicitly reuses right-closure target naturality;
no new rule or opaque proof is selected. General geometric composition remains
open, with exact passing ordinary-congruence and failing profile-composition
replays retained separately.

The [geometric word continuation](geometric_words/README.md) independently
constructs shape and restriction maps for every existing face word, with
explicit zero cases and the checked coordinate reversal. The 195-input scope
qualifies reversal involution, both public outer-square comparison directions
and a general directed-cell reading. Use `--mode geometric-words-integration`.
General geometric functoriality and all-dimensional comparison remain open.

The [word-action continuation](words/README.md) derives both native/walking
comparisons for all existing raw/public face words by internal indexed
induction. Identity/composition and whole Hom-index action also check.
Use `--mode face-words-integration` for the 190-input coupled scope. This
adds definitions and proofs only; whole index packaging and independent
geometric realization remain required.

The [outer-face continuation](faces/README.md) now qualifies both directions
of the outer face equations at arbitrary iterated-walking dimension and for
geometric squares. The selected native outer pair fixes the right tensor
coordinate. Three generic proof-time evaluation views and the existing
inverse-square theorem supply the comparison; no face equation is postulated.
Use `--mode outer-faces-integration` for the 182-input combined scope.
Inherited coordinates are covered by the later word induction; the complete common-index comparison remains open.

The [user-selected biclosed interface and all-degree result](biclosed/README.md)
now derive both geometric/native cube inverses at arbitrary internal n,
including zero. Use `--mode biclosed-integration`. Generic left-closure laws
are declared core structure; the nerve inverse is derived and retains its
original maps. The optional mixed/family-view branches below remain separate
historical replays and are excluded from this proof's required assumptions.

The [terminal-join continuation](../simplex_core/join_core_universality/README.md)
now adds the selected coherent walking/join core laws and derives the
all-degree simplicial inverse, including zero. `--mode simplex-integration`
checks that result together with the retained biclosed cube consumers.
It passes 174 inputs in 566.849s / 3,050,768 KiB at 1200s/4GiB. The original
modes and their exact input snapshots are unchanged. The shared manifest
keeps the new core assumptions distinct from the derived Nat proofs.

## Mixed-closure continuation

The [mixed-exchange candidate](mixed/README.md) reuses the existing geometric
maps on this structural runtime. Its two whole inverse paths and actual
inverse data check **relative to one additional declared generic evaluation
coherence**; this is separate from the native-arrow eta assumption. The
`mixed-*` replay modes keep that qualification explicit. Original cube modes
retain their original inputs and do not import the new coherence. The
geometric left-closure and recursive cube consumers are still to be completed.

The subsequent [right-closure family continuation](closure/README.md) derives
tensor-body and whole parameter-family reconstruction with the existing
uncurry operation. Its 87-input coupled scope passes without a new law or
rule. The original whole curry-map comparison and parameter compatibility
remain required; the family result is not relabelled as that map inverse.

## Remaining boundary

The original modes prove the iterated-walking comparison. The selected
biclosed mode now also proves the geometric/native comparison at every
internal dimension; the terminal-join continuation also proves the simplicial
levelwise inverse. Same-index face/degeneracy coherence, independent raw
higher-action diagnostics, production
promotion and frontend/final integration remain required. Existing concrete
cell computations are retained alongside the whole comparison proofs.
