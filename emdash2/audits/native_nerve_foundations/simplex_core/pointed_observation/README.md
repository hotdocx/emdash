# Pointed observation and the reverse join map

Date: 2026-10-29
Status: isolated whole pointed observer, reverse join map and actual output readback qualified relative to structural coherence; reverse recursion and inverses open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Predecessor: [whole join cone observation](../join_observation/README.md)
Evidence: [source-pinned replay records](../verification.json)

## Whole construction

Put G_A(C)=Functor_oplax_cat(A,C), P=PathOut_A(a), and
X(S,C)=S⁻_(T C)(G_S∘PathOut_C). The [pointed observer](pointed_section_candidate.lpfragment)
has the whole type

```text
observe(A,C,a) : G_A(C) → X(P,C).
observe(A,C,a)[H] = (H[a], H_* : P → PathOut_C(H[a])).
```

For an oplax α:H⇒J, the base arrow is α[a]. Its fibre is the whole oplax
comparison H_* ⇒ (precompose α[a])∘J_*. At p:a→b this is the PathOut arrow
with base α[b] and filler α[b]∘H[p] ⇒ J[p]∘α[a]. The
[comparison](oplax_pathout_candidate.lpfragment) is extracted from the
existing post/left internal action in the Odd-dual presentation. No filler,
inverse, boundary equation or equality-proof argument is supplied by a caller.

The [negative-total arrow](negative_data_candidate.lpfragment) is defined
from sigma_arrow using total duality at the fibre and total. Typed identity
readers expose the shared arrow/cell object classifiers; they assert neither
Odd(C)=C nor an equivalence between those categories. In particular, the
[dimension-two reader](odd_cell_reading.lpfragment) preserves the original
noninvertible cell and its endpoints.

The section over O(G_A(C)) has the actual induced-path object projection and
extracted oplax arrow projection. The whole observer is then a defined
composition of section_total_func, sigma_pullback_total_func and total O.
This does not restore the retired whole Pi/Sigma displayed-functor
identification.

For J=Join(1,S), let a be its apex and use the predecessor's actual
j_S:S→PathOut_J(a). [Shape restriction](shape_reindex.lpfragment) of G is
derived from the existing Cartesian internal Hom action, Even duality and
fixed whiskering. Its action through the existing negative-total coefficient
gives the [reverse join map](join_reverse.lpfragment):

```text
reverse(S,C)
  = Step(restrict(j_S))[C] ∘ observe(J,C,a)
  : G_J(C) → X(S,C).
```

This is an actual body with whole action, not an assumed inverse of the
forward realizer. The whole pointed object/arrow projections pass. The
reverse body passes in 103.068s / 444,956 KiB with 109 input files (receipt
`20261029T190733Z-3b78e0411fba46afa80a0edb9804b54d`). The earlier pointed
scope passes in 91.362s / 430,300 KiB with 61 inputs (receipt
`20261029T183717Z-8d1723f33a384004ac8d6af431b1ebb8`).

## Actual output computation

The [readback](join_readback.lpfragment) qualifies the reverse output itself:
its apex runtime-computes to H[a]; its entire path-diagram fibre agrees at
proof time with the existing native_join_pathout_image(H). The extracted
output diagram runtime-computes the original H-image of each join cross
edge, and its typed higher projection returns H applied to the original
extracted join cell. The original noninvertible cell remains present.
The canonical pointed observer's whole-arrow action also distinguishes two
unrelated input transformations with common endpoints.

The final 111-input scope passes in **101.295s / 445,848 KiB**, receipt
`20261029T191849Z-b24e1e10812647a29cc66ad085fd0614`.
The whole shape-restriction and diagram equations are proof-time comparisons;
the raw composite spellings are not selected runtime normal forms. No new
unification rule is needed for those comparisons. The operational path
projection uses the existing PathOut image constructor, avoiding a duplicate
semantic implementation.

## Structural boundary

Two new whole owners are structural admissions of canonical comma action:

- native_oplax_pathout_lift packages the extracted components as an oplax
  transformation, including its higher coherence.
- native_pointed_path_section packages those whole lifts as a coherent
  section over O(G_A(C)).

The lower computations do not derive all of that coherence. Qualification
and subsequent inverse arguments must retain this boundary explicitly.
The observer and reverse map are derived **relative to** those owners and
the predecessor's recorded coefficient interfaces. Shape restriction adds
no new naturality admission. No inverse equation is installed.

The attempted normal-identity rule for the lift fails subject reduction:
PathOut transport retains Sigma of an identity at Functor_cat(K,Cat_cart),
while the displayed identity action uses the Catd_cat(K) presentation.
The [exact candidate](oplax_unit_pending.lpfragment) is unselected, and its
[consumer](join_unit_pending.lpfragment) remains a failed replay. The
[independent identity proof](sigma_identity_proof.lpfragment) now derives
Sigma(id)≐id for both presentations on the unchanged production kernel:
3 inputs, 36.754s, receipt `20261029T191812Z-03e38022e1a749209fe8fdd6228dbc8b`.
It combines generic strict functor identity with congruence across the
existing displayed/ordinary carrier view. Thus the equation is available;
the lift's selected unit reduction still needs an owner-level computation
join. No new runtime/unification rule or global carrier conversion is installed.

## Replay and scope

Use `python3 emdash2/audits/native_nerve_foundations/simplex_core/replay.py`
with `--mode join-reverse-readback` for the selected result,
`--mode pointed-section-core` for the generic observer, or
`--mode join-reverse-core` for the whole join body.
`--mode pointed-sigma-identity-proof` proves the identity agreement on the
unchanged core; `--mode pointed-unit-pending` preserves the failed rule.
`--mode join-reverse-runtime-pending` preserves the overstrong literal
shape-composition assertion; `--mode join-diagram-runtime-pending` preserves
the subsequent literal whole-diagram assertion. Both now have checked whole
proof-time comparisons. The invalid extra negative control compared cells
with different dependent boundaries; its failure is retained as
`--mode join-reverse-negative-typing-pending`, not counted as a noncollapse
pass. The selected source retains the valid common-endpoint whole-arrow control. Operational
symbols have no equality-proof inputs.

The warning comparison with the preceding whole-cone receipt has no new
category, term-head family or rule pair. It reports 2,541 critical pairs and
181 replaceable patterns, with no parser issue. All common sources are
byte-identical; changed import order moves warnings between existing owners
and removes four Odd/Even composition reports. This is not a confluence
improvement claim. The optional same-order dependency-only check could not
launch during the bounded wait for another worktree's shared serial lock.
Its exact `--mode pointed-dependencies` assembly is preserved and explicitly
not counted as passed. The complete new consumer itself passed fresh.

The first 90s run stopped inside unchanged imports before the new owners.
The coupled scope therefore uses the existing 180s/2GiB profile, serial
execution, 64MiB file limit, no swap, subject reduction and
OCAMLRUNPARAM=o=20,v=1024. No default or tool policy changed. Exact earlier
attempt receipts and immutable input snapshots remain in the verification
ledger. No production file or main branch is changed by this audit.

The later [generic identity repair](../sigma_identity_cut/README.md) now
qualifies the whole lift unit and its component-first comparison on an
extended isolated core. This document's original failed reproducer and
source snapshot remain unchanged; no inverse follows from that repair.

## Next core step

Use the existing walking observer as the reverse recursion base. Internalize
the actual reverse join map's Cartesian C-naturality only with its explicit
profile and original component body; then form the dependent Nat successor
Ψ_(n+1)=Step(Ψ_n)∘reverse(S_n). Do not assume an inverse to make that
recursion typecheck. Whole inverse/index laws, the older forward realization
cell comparison, triangle Ψ-to-Φ boundary, structural unit/coherence joins
and production promotion remain required follow-up.

## Semantic reference boundary

[Ara–Guetta, arXiv:2503.08832v1](https://arxiv.org/html/2503.08832v1)
uses strict omega-categories and distinguishes Cartesian coefficients from
lax/oplax transformation structure. Its introduction and §3, paragraphs
41–47, formulate comma objects by universal directed squares and relate the
Grothendieck construction to that framework. This is background for the
chosen comma-action interface. No theorem proving this candidate's exact
higher profile or computation has been imported. Its oplax orientation is
checked directly from the repository's internal-action conventions.
