# Coherent terminal-join/coslice universality

Decision: 2026-11-07 UTC
Status: qualified non-library all-degree simplicial inverse; common-index coherence and promotion remain open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

The user selected **Use core universality (Recommended)** for the terminal
join/coslice interface, including coherent β/η for the existing maps. The
generic core laws are declared structure; the simplex Nat recursion remains
a derived construction.

## Exact interface

Let F₀ = Functor_cart_cat(Cat_cart,Cat_cart), Gₛ the existing oplax-diagram
coefficient, N the native-arrow coefficient, and Step the already implemented
negative-total coefficient functor. The existing arrows in F₀ are:

```text
walking encoder : N → G_[1]
walking observer: G_[1] → N

realizeₛ : Step(Gₛ) → G_(1⋆S)
reverseₛ : G_(1⋆S) → Step(Gₛ).
```

The [core interface](core_interface.lpfragment) supplies coherent inverse
laws for these actual arrows. The walking laws are the coefficient-level
form of the selected walking classification; this coherence is explicitly
admitted, not inferred from unrelated pointwise equality proofs. The generic
terminal-join laws apply to arbitrary S and retain the original realizer and
pointed observer/restriction bodies. They assert no general binary-join
associativity and no dimension-specific nerve inverse.

The independent native successor remains the negative total of
x ↦ Gₛ(PathOut_C(x)). It is not defined as the geometric mapping category.
This selected interface concerns terminal-left joins, which are the actual
shapes used by the simplex recursion. Broader binary-join semantics and
higher functorialities are separate questions; the reference
[Ara–Maltsiniotis paper](https://arxiv.org/abs/1607.00668) distinguishes the
join/slice adjunctions from its broader higher-functoriality investigations.

## Derived recursion

The [proof-only recursion](inverse_recursion.lpfragment) first states its
coherent core premises explicitly, then builds the two inverse laws using
internal Nat elimination, `iso_evidence_fmap` for Step, and ordinary
isomorphism composition. Its proof state cannot change the selected arrows.
Evaluation at C turns that whole coefficient comparison into the original
native/geometric encoder and decoder. Neither operational map gains an
equality-proof argument.

The [zero comparison](zero_comparison.lpfragment) keeps the original
exchange-defined simplex encoder. It compares it with the already-qualified
constant encoder through their shared whole evaluator. The
[all-degree assembly](all_inverses.lpfragment) then uses those actual maps at
zero and the coefficient recursion in positive degrees.

For every C and internal n, the result has type:

```text
IsoEvidence Cat_cat
  (native_simplex_cat C n)
  (Functor_oplax_cat (native_join_simplex_shape n) C)

to   ↝ native_join_simplex_encode C n
from ↝ native_join_simplex_decode C n.
```

Both whole composites equal their respective identities. The accompanying
`native_simplex_omega_along` fixes the original encoder as its forward map.
These are derived whole inverse proofs, not new runtime eta reductions.
The independent native levels have not been defined as geometric mapping
categories, and no operational constructor receives an equality argument.

## Computational join β

The [whole-cross clause](cross_beta.lpfragment) computes the existing
propositional action-derived cross β at the join-recursion constructor.
It returns the actual supplied internally natural cross datum. The
[controls](cross_beta_controls.lpfragment) check whole data, its component
functor, its extracted intrinsic naturality cell, and rejection of a
different cross datum with the same branches.

The clause must occur after the existing branch β rules: subject reduction
needs them to identify the target family. Its original earlier placement
failed that check; moving the same clause after the projection ladder passes.
The existing `join_map_extend_cross_beta` can consequently be given its
reflexivity body instead of remaining a separate proof constant.

The old specialized raw triangle-cell image assertion still fails at its
boundary presentations. A four-clause branch-Hom trial did not resolve that
failure and is not selected. No passing result is claimed for that assertion.
The separately checked action-derived cross/naturality observations retain
their exact scope; they are not relabelled as the raw triangle conversion.

The generic binary join-η experiment is also unselected. Its whole parameter
reassembly check is useful reference evidence, but the active recursion uses
the user's narrower terminal-join/coslice interface instead.

## Qualification and replay

The complete **174-input coupled scope passes in 566.849s / 3,050,768 KiB**,
receipt `20261107T030806Z-b62fc2df30934bfaa59ea46311313c3d`.
It checks the whole coefficient recursion, the original zero encoder,
all-degree actual inverse projections, the derived whole-cross compatibility
proof, independent decoded-triangle/three-cell consumers and the retained
cubical inverse/graph consumers. The independent native Ω normal form is
retained. The concrete consumers occur before the new join core laws.

Subject reduction, warnings, serial execution, the 64MiB file limit and
no swap remain enabled, with explicit 1200s/4GiB and `o=20,v=1024`.
No new proof command exceeds 0.5s apart from its imports. Import and existing
consumer costs remain a performance concern; this is not a claim that the
whole scope has become inexpensive.

The whole warning inventory contains 2,937 critical pairs and 181 replaceable
patterns, without parser issues. Every family kind and term head occurs in
the prior cubical, recursive-simplex or structural-native scopes. The revised
core prefix has exactly the earlier biclosed counts, families and heads:
2,090 critical pairs and 176 replaceable patterns. Warning comparison does
not certify confluence. The new rule's inferred-slot audit has one explained
owner guard and no unreviewed compound slots.

The initial 600s and 900s attempts stopped in existing imports before the
new recursion. Loading generic proof producers before shape-specific rules
avoids those late generic checks. A subsequent 2GiB coupled run completed
the core but exhausted allocation in an existing constant-diagram import
(680.123s / 1,819,368 KiB). The identical source passed with the existing
4GiB coupled allowance after observing 8,859 MiB of available host memory.
The failed input snapshot is retained; no global resource defaults changed.
An interrupted authoring run and unselected alternatives also retain their
exact receipts in the [shared manifest](../../cube_structural_eta/verification.json).

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode simplex-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode simplex-integration
```

The replay extends the selected biclosed assembly. Every older replay mode,
source pin and expected input snapshot is preserved. Production sources are
unchanged; the cross clause and the reflexivity body of the existing cross
compatibility proof are applied only to the audited copies.

## Remaining boundary

Both cubical and simplicial branches now have all-degree levelwise inverse
constructions on their selected generic core interfaces. Next qualify the
whole target/index comparisons and same-index face action before expanding
degeneracy theory. Remaining literal higher-action diagnostics, including
the original triangle-image boundary conversion, stay explicit. Production,
frontend and final document integration remain required. This result is not
yet a same-index simplicial nerve equivalence.
