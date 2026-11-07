# All face words in the iterated-walking comparison

Date: 2026-11-07
Status: qualified non-library action on all face words, both comparisons, identity/composition and whole Hom action
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [whole outer-face comparison](../faces/README.md)

This continuation reuses the existing `RawCubeFaceCode` and `CubeFaceCode`.
It introduces no index syntax, primitive map, rewrite/unification clause,
comparison axiom or operational equality argument.

## Independent word action

Write Wₙ(C) for n iterated oplax walking-diagram categories and Nₙ(C) for the
original native cubical levels. The [action](action.lpfragment) uses the
existing generated `ind_RawCubeFaceCodeData` eliminator:

```text
W[∅]   = id_C
W[L f] = W[f] ∘ ev₀
W[R f] = W[f] ∘ ev₁
W[* f] = G(W[f]),       G(A)=Functor_oplax_cat(WalkingArrow,A).
```

Every result is a whole functor Wₙ(C)→Wₚ(C). The action is independently
computed from evaluation and postcomposition; it is not defined by
conjugating the native action with an equivalence. Public codes use the same
existing set-truncation decoder as the native action.

## Derived compatibility

The [inherited-step proof](inherited.lpfragment) specializes the existing
Cartesian walking-observer admission and its actual coefficient action.
The preceding capability theorem compares the old native lift's P with the
canonical strict-functor capability. No capability is erased at runtime.

A second structural induction proves, for every well-typed raw word f:p→n,

```text
N[f] ∘ Dₙ ≐ Dₚ ∘ W[f].
```

The empty case uses identities. L/R use the qualified whole outer-face
comparisons. The inherited `*` case uses the observer's whole naturality and
ordinary functoriality of G. The proof's induction hypothesis is never an
argument of an operational map.

The same equation holds for arbitrary public codes. The existing inverse-
square theorem, with the retained original inverse maps, derives

```text
Eₚ ∘ N[f] ≐ W[f] ∘ Eₙ.
```

Changing the code on one side of the whole comparison is rejected. All
source/target dimensions are internal variables, not generated examples.

## Coherence and internal Hom action

The [coherence module](coherence.lpfragment) derives identity and composition
through the already-qualified native code laws and cancellation by Dₚ:

```text
W[idₙ] ≐ id_Wₙ
W[g∘f] ≐ W[f] ∘ W[g].
```

It also supplies a whole functor

```text
Hom_(Op(SemiCubePlus))(n,p) → Cart(Wₙ(C),Wₚ(C)).
```

Its object action is the original W[f], and its higher action comes from
the existing path lift of the LF code function. Dimension-one opposite
swaps the endpoints and leaves the Hom category intact, so this source is
`Path_cat(CubeFaceCode(p,n))`. The rejected preliminary R-wrapped source
was an authoring variance mistake, not a missing duality principle.

## Qualification and replay

The final **190-input coupled scope passes in 333.308s / 1,616,484 KiB**,
receipt `20261107T054217Z-fed112215404466b84b2f0036e9794d0`.
It retains both previous all-degree inverse constructions, outer-face proofs,
the independent native Ω normal form, changed-code/endpoint controls and a
runtime readback of the whole Hom functor on an arbitrary code-equality path.
The new proofs and computations have no command above 0.5s apart from imports.

Subject reduction, warnings, serial execution, 64MiB file limits and no swap
remain enabled, with the existing 1200s/4GiB allowance and `o=20,v=1024`.
The smaller 188-input word scope and 189-input coherence scope passed before
the final higher consumer. The rejected R-wrapped Hom action remains recorded
as an authoring variance error; no foundation or duality rule was changed.

There are 2,936 critical-pair reports and 181 replaceable patterns, with no
parser issues and no new family kinds/term heads. Importing the existing
semicubical code/index owners exposes seven additional reports in the known
composition/identity families. This is diagnostic evidence, not confluence.
The new source adds definitions and proofs only; manual inspection confirms
no new rewrite/unification clause or primitive map.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode face-words-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode face-words-integration
```

Exact source pins, the earlier scope results, the failed variance experiment,
and the resource profile are in the [shared manifest](../verification.json).
Production sources and all previous replay modes remain unchanged.

## Remaining boundary

The whole walking nerve and its comparison as objects of the index functor
category still need packaging. The code-Hom functor and arrowwise laws are
not relabelled as that whole comparison. The [geometric continuation](../geometric_words/README.md)
now supplies independent maps for all words; their general functoriality and
comparison, remaining degeneracies and final production/frontend qualification
remain open.

A later use of `strict_pointwise_equivalences.lp` must preserve its explicit
profile and trust boundary: despite its historical name, the inherited
assembler accepts a general whole transformation and declares whole laws.
The current word proofs do not use that assembler. They use already retained
whole inverses and the explicit strict walking admission.
