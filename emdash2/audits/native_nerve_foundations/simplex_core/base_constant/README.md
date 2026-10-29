# Whole constant-base and source/apex assembly

Date: 2026-10-29
Status: qualified isolated whole source/apex derivation and actual join realizer; recursive integration and inverse/index gates remain open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Predecessor: [whole exchange target-naturality](../exchange_target/README.md)

This tranche closes the predecessor's whole base-to-constant-apex equation.
Its independent 71-input proof passes with subject reduction in 125.222s /
450,156 KiB (receipt `20261029T135411Z-3d7db13f7f584c32a21b3431606ef459`).
The result is an equality of whole S-functors into the mapping category:

```text
native_join_source_family(S,C) ≐ const_S(native_join_apex_func(S,C)).
```

It is not inferred from point observations. No equality proof is an operational
input, no whole nerve inverse is assumed, and production remains unchanged.

## Construction

Write G_S(C)=Functor_oplax_cat(S,C), and let Δˣ denote the predecessor's
constant-diagram constructor. The [product-unit proof](product_unit.lpfragment)
uses sigma_ind and the actual terminal-valued equivalence to reconstruct a
product-valued functor. It adds no product eta rewrite or terminal-category
collapse. The [terminal-source elimination](terminal_elimination.lpfragment)
reuses the existing section/Sigma totalization presentation. The
[general elimination](base_elimination.lpfragment) then proves

```text
T_E(s ∘ t_E) ≐ s ∘ π_E,
```

where t_E is canonical terminal weakening and T_E is the existing
sigma_const_target_func. Explicit associativity steps preserve the projection
cuts that runtime left-association can otherwise hide.

Two diagram compatibilities are structural inputs with scoped proof-time
views, rather than theorems inferred from earlier point computations:

- [G_S preserves canonical weakening](weakening_view.lpfragment), retaining
  the entire original coefficient, family and section;
- [total duality preserves Δˣ](constant_dual_view.lpfragment), reversing the
  shape and target together and matching only the constant-identity input.

The structural [right product-projection view](product_right_view.lpfragment)
mirrors the existing left projection. The earlier
[section/Sigma presentation](../../section_sigma_totalization_owner.lpfragment)
is reused unchanged. The two diagram views use actual evaluator/coefficient
heads and explicit dual involutions, without folding arbitrary expressions
into new opaque owners.

The positive diagram-total base law follows by applying these comparisons to
s=id. [Negative totalization](negative_base.lpfragment) transports that law
through the actual duality and Sigma maps. Whole exchange and its previously
proved constant-diagram readback finally give the
[source/apex comparison](source_apex.lpfragment).

## Generic constant-source transformation

The [exact production graph prefix](const_source_graph_prefix.lpfragment)
retains its protected helpers and adds a public defined consumer in their
owner. It constructs, for an ordinary lax eta:const_K(a)⇒G,

```text
pathout(eta) : K → PathOut_C(a).
```

The body uses tapp1_int_cart, the existing graph target section, section
totalization, the product projection and total duality. No new comparison
cell is supplied. Its whole type and object readback `(G[k],eta[k])` pass
independently in 29.529s (receipt
`20261029T140923Z-955b60a14c4040b186c3625259cc76e0`). The earlier attempt to
call protected helpers from another module was rejected; owner placement
resolves that source-level error without changing their visibility.

## Actual whole join consumer

Let X(S,C) be the existing negative Sigma parameter category, A its actual
apex projection, and L:X→G_S(LaxArrow(C)) the derived native-arrow diagram.
The [defined realizer](realizer.lpfragment) uses the existing native
universal transformation src⇒tgt, whole lax postcomposition and precomposition
to build

```text
eta : const_S(A) ⇒ target_family(S,C).
pathout(eta) : S → PathOut_[X,C](A).
realize(S,C) : X(S,C) → G_Join(1,S)(C).
```

The last map is the already constructed parameterized cone applied to those
actual inputs. Its whole apex and cross-edge computations pass in
that consumer. The [boundary view](source_apex_view.lpfragment) exposes only
the independently proved source/apex equation to elaboration: it constrains
the actual native diagram, parameter category and apex, and rejects unrelated
maps. It is not a newly postulated mathematical source equation or an
operational transport by an equality proof.

The earlier [consumer without the view](realizer_before_view.lpfragment)
reaches precisely this source typing obligation after the reused dependencies
pass. Its replay preserves that failure. The universal-arrow owner differs
from its prior source only in its dependency header; the postcomposition
component/pre-action and total-dual unit rules are reused unchanged at their
qualified core positions. This audit does not import the unrelated earlier
triangle comparison test chain merely to obtain the universal arrow.

## Qualification boundary

The independent whole source/apex scope has the predecessor's 2,443
critical-pair and 181 replaceable-pattern warnings. The final **78-input**
join scope passes in **84.111s / 441,260 KiB**, receipt
`20261029T150704Z-482d12173f7f45dfa7030539f292a10e`. Its 2,497 critical-pair
and 181 replaceable-pattern reports exactly match the same-order before-view
scope, including mapped locations, term heads and rule families; neither has
parser issues. The additional warnings relative to the smaller proof scope
belong to the reused postcomposition and universal-arrow dependencies.

The view needs one [derived cancellation](total_odd_cancellation.lpfragment):
O(Odd(O(C))) ≐ Odd(C). Its proof is checked before its elaboration view,
using only the earlier commuting comparison and total involution. The
before-view failure therefore identifies a missing two-step unification
comparison, not a new duality axiom. The typed-reflexivity and changed-category
controls pass. [Source/apex view controls](source_apex_view.lpfragment) reject
an unrelated apex or arbitrary input diagram; the [base controls](controls.lpfragment)
retain the original section, constant diagram and apex.

The [constructor readback](realizer_readback.lpfragment) also passes in the
combined **80-input** scope: **90.387s / 440,132 KiB**,
receipt `20261029T150852Z-93db977b016c44dc9e8124fb977498f6`. Evaluating the realizer's whole
cross transformation at `(x,OddDual_func(D))` returns the original outgoing
arrow `sigma_Snd(D[s])`. An unrelated outgoing arrow is rejected. The generic
PathOut object computation is included, and the entire warning inventory is
unchanged from the 78-input join scope. This does not yet identify the actual
image of the join's extracted higher cross cell.

The explicit 180s/2GiB profile, serial guard, file cap and existing GC setting
remain unchanged. One earlier 180s timeout stopped during unchanged core
import; a later retry reached the actual proof obligation. It is retained as
a timeout, not attributed to host load without evidence. Serial-guard busy
receipts launched no checker. Rule/LHS and document checks pass.

The parent replay provides `join-realizer-readback`, `join-realizer-core`, `base-constant-source`,
`constant-source-pathout`, `base-weakening-before`, `base-constant-dual-before`,
`join-realizer-before-view` and `join-realizer-before-duality-view`.
All modes verify exact receipt source closures before invoking the guarded
checker; `--assemble-only` performs only that reconstruction. Their status
separates qualified results from expected missing-view failures.

The actual join realizer is now constructed. Whole Cartesian C-parameter
admission and integration into the independent native Nat recursion remain
next. The action-derived join-cell image, remaining triangle comparisons,
whole inverse/index laws and production promotion remain open.
