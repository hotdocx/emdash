# Terminal-join vertex and walking-unit coherence

Status: qualified non-library vertex/unit interface and derived all-dimensional boundary comparisons, 2026-11-13; all-word/indexed obligations remain open.
Parent: [recursive keep comparison](../join_keep_coherence/README.md).

## Purpose and mathematical boundary

The previous whole first-face comparison starts in native dimension two.
This slice supplies its walking-arrow-to-vertex boundary and the first-vertex
comparison, while preserving every previously constructed level encoder.
The original zero encoder is the constant diagram obtained by mixed exchange;
its encoded terminal source is retained. No `OddDual(Terminal)=Terminal`
identification is added.

Write F₀ = Cart(Cat_cart,Cat_cart), G_S for the oplax diagram coefficient,
Step for the existing negative-Sigma operator, and e₀ for the zero encoder.
The only new operational owner is its whole coefficient internalization:

```text
e₀ : id ⇒ G₁
(e₀)_C = native_constant_diagram_exchange(1,C).
```

Its strict coefficient naturality is structural admission. It is not inferred
from the existing fixed-C zero inverse. There is one component projection rule;
no immediate whole-head unfolding or projection-order commuting rule is added.

Two explicit refinements of the selected coherent terminal-join core are:

```text
restriction(inl) ∘ realize_S = e₀ ∘ apex_(G_S)
walking_encoder = realize₁ ∘ Step(e₀).
```

They relate the existing whole maps. They are **assumed core coherence**, not
newly derived theorems from component equality. Before importing those fields,
the audit checks the first equation's whole-functor component using the
previous generic branch theorem, and observes the actual Step(e₀) on native
edge data. In particular,

```text
Step(e₀)_C(x,y,u) = (x,constant_diagram(y,u))
connecting_arrow(realize₁(Step(e₀)_C(x,y,u))) ↝ u.
```

These are computations on the actual maps, before the whole walking-unit
field is imported. The complete terminal-diagram evaluation/constant inverse
retains all PathOut data. Negative controls keep the two endpoints and
unrelated edge values distinct. The absent direct reflexivity proofs are recorded as an
implementation boundary, not a semantic impossibility result.

## Derived consumer

Apex naturality gives the left branch after any coefficient map. Drop
naturality and the existing endpoint unit paths then give both walking
endpoint comparisons. The whole encoder coefficient is extended to all
internal n by the original Nat cases, and its evaluated component agrees
with the original `native_join_simplex_encode C n` by Nat induction.

The first-face and first-vertex coefficient comparisons at every internal
n are derived by Nat induction. These can be consumed by Step and by the
existing coefficient evaluation functor; no equality proof is an argument
to an encoder, face map, native datum or restriction operation.

The general join shape-coherence/recursive keep theorem remains the parent
construction. All-word native/geometric compatibility, empty augmentation,
whole same-index simplicial assembly, required degeneracies and production
integration remain open. The next proof should use the existing
`raw_simplex_positive_ind`: first-vertex compatibility for its vertex case,
first-face compatibility and restriction composition for skip, and the
parent recursive keep comparison for keep. Preserve the existing reversal
when transferring the result to public face codes. Review the whole
identity/composition laws of the defined `native_oplax_shape_reindex` first;
do not infer coefficient equalities from their components. The full nerve
equivalence is not asserted here.

## Qualification

The 160-input independent component scope passes in **676.404s /
1,372,168 KiB**, with a 900s/2GiB guard:
`20261113T184937Z-2e6eaf2e72b841958077477aacd6bbe9`.
The expensive commands are inherited imports (675.22s before the component
proof); no new declaration/proof command exceeds the 0.5s reporting threshold.
The warnings retain the parent categories, families and heads: 2,911 critical
pairs and 181 replaceable patterns. Eight inherited reports move between
owners in this import order; none belongs to the new zero projection rule.

The expanded qualification uses explicit 1200s cumulative import headroom
following the 676.404s predecessor, retaining the 2GiB memory cap, subject
reduction, warning output, serial lock, file limit and no-swap containment.
Normal defaults and tooling are unchanged. Source fragments are retained
authoring inputs; emitted LP and immutable input snapshots are checked.
The first expanded run reached and passed the actual Step/edge and connecting
arrow readbacks, then failed at the source endpoint proof after 632.069s:
`20261113T190150Z-f98f674696234c24bf352e56151b9c1d`. The failing inline
congruence unfolds one terminal restriction to `hom_postcomp_fapp1_fapp0`
while the following proof retains the original defined reindexing expression.
[The exact earlier strategy](walking_endpoints_before.lpfragment) is retained.
The revision stages ordinary postcomposition congruence in an arbitrary
category before specializing the coefficient and terminal restriction. It
adds no axiom, rewrite or proof-time unifier. That partial staging still
fails at the bridge between the named native-arrow coefficient and Step(id)
(508.599s; `20261113T191411Z-b23960abb0b8494295c03e759e692672`).
[That second strategy](walking_endpoints_staged_before.lpfragment) is also
preserved. The current revision stages the unit-specialized Apex law with a
neutral coefficient, reuses the existing `native_simplex_drop_from_vertex_path`,
and applies the branch fields through generic pre/postcomposition congruence.
The two native-arrow endpoint proofs thus keep one coefficient presentation
throughout. The revised **178-input qualification passes in 394.554s /
1,365,160 KiB**, at 1200s/2GiB:
`20261113T192530Z-c930d14afb98426f8db540a413de9e57`.

The independent component import accounts for 394.06s; the remaining unit
readbacks, generic endpoint proofs, whole encoder component comparison and
all-dimensional boundary proofs complete in less than one second afterward.
No new proof/declaration command exceeds the 0.5s reporting threshold. The
native Ω readback and changed-edge/endpoint controls pass. Time differences
between runs are recorded without attributing them to host load or changing
tooling.

The [warning review](warning_review.json) matches the independent component
baseline exactly, including locations, and preserves the parent's categories,
families and heads. No new rewrite/unification warning is introduced. All 187
parent integration inputs rehash unchanged; 158 occur in the fresh scope,
alongside nine new files and eleven inherited zero/unit dependencies. The
unchanged parent integration evidence is carried forward without another
aggregate. This is not a global confluence or consistency certificate.

[Verification metadata](verification.json) pins exact sources, failed and
passing receipts, checker and resource profiles. The [replayer](replay.py)
reconstructs the sources from the pinned parent:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_vertex_coherence/replay.py --mode vertex-qualification
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_vertex_coherence/replay.py --mode component
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_vertex_coherence/replay.py --mode before-staged-congruence
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_vertex_coherence/replay.py --mode before-unit-specialization
```

`--assemble-only` verifies the exact input snapshot without repeating a
check. The two `before-*` modes deliberately reproduce their recorded proof
failures. Their original trailing blank lines are retained for byte-exact
receipt replay; the whitespace review excludes only those two historical
fixtures. No production source, registry or frontend owner changes here.
