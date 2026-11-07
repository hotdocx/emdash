# Composition of the independent geometric face-word action

Date: 2026-11-07
Status: qualified non-library all-code geometric identity/composition and actual index-Hom consumers; common-index comparison remains open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [generic accumulation repair and tensor laws](../tensor_composition/README.md)

The original shape and restriction maps are unchanged. Their composition laws
are now derived for every well-indexed raw/public face-code pair. No native
encoder/decoder is used to define those maps or supply their composition law.
The coupled check imports earlier native consumers as integration evidence.

## Whole coordinate laws

The [axis proofs](axes.lpfragment) read the existing whole coevaluation square
through fixed profile evaluation. They derive both coordinate naturality
equations for an arbitrary strict map F:B→D, preserving whole functors.
The [endpoint proof](endpoints.lpfragment) then covers all zero/positive
source and target combinations of the existing keep-map:

```text
keep(F) ∘ first_face(a) ≐ first_face(a) ∘ F.
```

The point and projection branches remain explicit. Neither I⊗1=I nor a new
tensor-unit comparison is assumed. No new runtime or proof-time rule is added.

## Indexed word recursion

The [dependent case operations](cases.lpfragment) are definitions using the
existing indexed-word induction and universe-valued Nat recursion. They expose
the nil case at target zero and the L/R/* cases at a nonzero target. They add
no constructors, recursor axioms or dimension-equality witnesses. Operational
shape maps retain their original arguments.

The [physical-order proof](physical_composition.lpfragment) uses those case
operations, the endpoint law, and the previously derived tensor composition:

```text
H[raw_comp(g,f)] ≐ H[g] ∘ H[f].
```

All well-indexed pairs are covered, including zero dimensions. This does not
assert composition of the keep-map for arbitrary dimension-decreasing maps;
the proof uses the actual coface-code indices, without restricting the set of
admitted coface codes.

The [suffix laws](append_composition.lpfragment) and
[reversal proof](reverse_composition.lpfragment) establish:

```text
reverse(raw_comp(g,f)) = raw_comp(reverse(g),reverse(f)).
```

This is reversal of the existing coordinate words to match the public
rightmost-coordinate convention. No geometric tensor symmetry or coordinate
permutation map is introduced.

## Public maps and the actual index Homs

The [decoding proof](decode_composition.lpfragment) uses nested restricted
truncation induction into the already classified set of raw codes. Equality
is then mapped into the whole functor carrier; there is no unrestricted
elimination of a set truncation into Cat.

The [public composition proofs](composition.lpfragment) therefore give:

```text
shape(gf) ≐ shape(g) ∘ shape(f)
restrict(gf) ≐ restrict(f) ∘ restrict(g).
```

The final restriction step reuses the existing
[staged oplax-precomposition proof](restriction_composition.lpfragment),
without importing its unrelated evaluator-reindexing continuation. Direct
reflexivity at that step failed; the retained generic proof resolves the
conversion without a new rule or assumption.

The [consumers](controls.lpfragment) read identity and composition through the
actual `geometric_cube_face_hom` over `Op_cat(SemiCubePlus_cat)`. They use the
existing comparison between public code substitution and categorical index
composition. A changed-endpoint control rejects replacing the inner face.
The previous general directed-cell and native Ω readings remain in the
coupled scope.

These are whole-functor laws for the coded action. They are not yet a packaged
whole geometric/native nerve comparison on the common index.

## Qualification and replay

The **220-input coupled scope passes in 394.408s / 1,622,936 KiB**, receipt
`20261107T103206Z-6a6fe0514d934e74814a67c4a7b0d709`. It retains the existing
1200s/4GiB, `o=20,v=1024` profile, subject reduction, serial execution, 64MiB
file limit and no swap; 12,723 MiB host memory was available before launch.
Defaults and named profiles are unchanged.

Warning categories, families, heads and locations match the preceding
210-input tensor scope exactly: 2,936 critical-pair reports, 181 replaceable
patterns, no parser issues. New proof/control commands remain below the 0.5s
reporting threshold, apart from imports. This is not a confluence certificate.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-composition-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-composition-integration
```

The [manifest](../verification.json) preserves focused axis, endpoint,
physical-word, reversal and public-composition receipts, plus the failed
`geometric-public-composition-reflexivity` diagnostic. Focused dependencies
are exact definition-only slices of existing operators; the coupled mode uses
their canonical owners. All new modules contain definitions/proofs/assertions
only. Production sources and earlier replay modes are unchanged.

## Next boundary

Construct the all-word compatibility of the existing geometric/native
encoder and decoder, then package the common-index comparison and its actual
inverses. Keep any additional closure/reindexing contract explicit rather
than inferring it from fixed-parameter beta/eta. Simplicial index coherence,
both degeneracy extensions, remaining raw higher diagnostics, and production,
frontend and final integration remain required by the goal.
