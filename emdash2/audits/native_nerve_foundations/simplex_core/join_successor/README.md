# Whole ingredients for the join successor

Date: 2026-10-28
Status: qualified isolated whole maps and readbacks; final native join realizer remains open
Parent: [terminal-join cone](../join/README.md)
Evidence: [source-pinned replay](../verification.json)

## Parameterized cone construction

The [parameterized constructor](parameter_family.lpfragment) uses the previous
cone construction inside the ordinary lax mapping category, followed by the
existing mixed diagram exchange:

```text
F : K → C
D : S → PathOut_(Functor_cat(K,C))(F)

cone_K(F,D) : K → Functor_oplax_cat(Join(1,S),C).
```

This consumes one coherent whole D, not a list of pointwise diagrams with
external naturality proofs. Exchanging back recovers the entire shape functor
`Join(1,S) → Functor_cat(K,C)`. In the triangle instance, its cross-edge
observation recovers the original whole lax transformation a across K.
The supplied cross-section retains the whole modification φ. This last
statement remains distinct from the pending action-derived image of the
join's own cross cell.

## Negative totalization and diagrams

Write O=TotalOp_cat, R=CoAbove2_cat, and G_S(C)=Functor_oplax_cat(S,C).
The [diagram-duality map](total_duality.lpfragment) has type

```text
δ_(S,C) : O(G_S(C)) → G_(O(S))(O(C)).
```

Its body is `OddDual_func(TotalOp_func_func(OddDual(S),OddDual(C)))`.
Both the index and target reverse. The wrong-index control rejects replacing
O(S) by S. Actual oplax transfor action retains the existing TotalOp_transf
and rejects an unrelated transfor with the same endpoints.

Four structural proof-time comparisons express commutation of O with OddDual
and EvenDual on categories and actual strict functors. They retain every
underlying category/functor and do not choose a new runtime normal form. The
initial literal object equality therefore failed; the correctly typed
proof-time object comparison passes. Removing these views restores the
whole map's three category-presentation typing failures.

The [Cartesian coefficient naturality](dual_coefficient.lpfragment) of δ is
an explicit structural internalization with the computed δ components. It is
not claimed as a theorem inferred from those components. Restricting this
whole root along R(E) gives the required family map; no comparison cell is
an argument supplied by the user.

For any admitted E:K→Cat_cart, put

```text
S⁻_K(E) = O(Σ_(R K) TotalOp_catd(E)).
```

The [negative total comparison](negative_total.lpfragment) is the defined map

```text
κ⁻_(S,E) : S⁻_K(G_S ∘ E) → G_S(S⁻_K(E)).
```

First apply Σ to the restricted δ-family, then use the earlier positive
Sigma/diagram comparison with index O(S). Applying O to that composite and
then δ with index O(S) gives the displayed result. The second reversal
restores S; no shape self-duality, colimit preservation or nerve inverse is
assumed. The earlier oplax coefficient body is reused verbatim except for
removing its unnecessary triangle-realizer import.

The [fixed-fibre readback](readback.lpfragment) decodes an input D:S→E[k]
to a whole diagram in S⁻E. At s its object computes to `(k,D[s])`. Its whole
Hom map is typed at those constructor endpoints; its capped arrow recovers
the original D[p] in the fibre projection. This is actual computation of the
defined total comparison, not a supplied object contract or opaque decoder.

## Canonical native input and next assembly

With P_C=PathOut_cat_func(C), the [canonical input](source.lpfragment) is

```text
X_(S,C) = S⁻_(T C)(G_S ∘ P_C)
A_(S,C) : X_(S,C) → C
L_(S,C) : X_(S,C) → G_S(LaxArrow_cat(C)).
```

A is the actual negative Sigma base projection. L is κ⁻ specialized to P_C.
Mixed exchange gives a whole S-diagram of X-parameterized native arrows;
postcomposition with native source/target gives two whole families
`S → Functor_cat(X_(S,C),C)`. These are constructed maps with full generic
action, and the apex computes to the original x at a constructor input.

The final successor is **not yet constructed**. Its next specific boundary
is the whole comparison between the source family and `const_S(A_(S,C))`.
The native universal transformation must then supply the coherent PathOut
diagram needed by cone_K. This must be assembled through actual owners,
without making an equality proof or independently supplied comparison an
operational input. The earlier join-cell image, inverse/index laws and
production promotion remain open. In particular, the construction above is
not a claimed equivalence `X_(S,C) ≃ G_(Join(1,S))(C)`.

## Qualification

The combined 44-input scope passes with subject reduction in **173.751s /
325,240 KiB**, using the explicit 180s/2GiB profile and existing GC setting.
The same existing-owner baseline passes in 158.432s / 316,740 KiB. Both have
2,439 critical-pair and 181 replaceable-variable warnings, with unchanged
term-head/rule-family inventories and no parser issues. Two pre-existing
Sigma-introduction/labelled-singleton identity peaks move their reporting
location with import order; other mapped locations agree. No confluence or
performance-generalization certificate is implied.

The ordinary parameterized cone passed independently before the duality work
(91.293s). The first duality attempt reached 90 seconds during imports;
the measured replay extended only time to 180 seconds, retaining 2GiB.
Typed duality and its controls passed in 73.796s, the negative total in
93.722s, and the earlier object/Hom readback in 90.885s. The final combined
scope includes the stronger arrow observation. Rule-LHS and exact assembly
audits preserve original owners, every source argument and old replay modes.

Use the parent replay with `join-parameter-family`, `join-successor-core`,
`join-successor-dependencies`, or `join-successor-duality-omission`.
The omission mode intentionally fails at the recorded whole map declaration.
These are non-library candidates; the production source, frontend pins and
local main baseline remain unchanged by this tranche.
