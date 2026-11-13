# Whole native simplex face composition

Date: 2026-11-13
Status: qualified non-library whole native identity/composition on the nonempty index; comparison/augmentation/assembly open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [identity and coefficient units](../face_coherence/README.md)

This continuation preserves all existing native and geometric maps. It adds
proofs only: no runtime rule, unification rule, new assumption, operational
path argument, or production source change.

## Whole coefficient algebra

The [keep law](keep.lpfragment) derives preservation of composition for all
zero/positive dimension cases from the existing strict Step functor.
The [endpoint laws](endpoints.lpfragment) derive first-face/keep and
first-vertex/keep compatibility from whole operator naturality. Their zero
branches use the previously qualified endpoint-unit paths through explicit
congruence. The original maps U and V remain arguments of the whole equations:

```text
keep(V ∘ U) = keep(V) ∘ keep(U)
d_p ∘ keep(U) = U ∘ d_n
a_p ∘ keep(U) = a_n.
```

These are coefficient transformations, retaining the whole C-parameter, not
only point equations at one category C.

## Indexed proof and public face maps

The [case operations](cases.lpfragment) are defined from the existing raw
word induction and internal Nat elimination. They expose zero-target,
nonempty-head and one-vertex cases, then derive induction on nonempty words.
There is no new face syntax, recursor axiom or dimension-equality input.
The zero-target contradiction is confined to proof elimination of an
impossible indexed word; it adds nothing to operational face signatures.

The [physical-order proof](raw_composition.lpfragment) covers every nonempty
raw face pair. Its vertex branch uses the one-vertex case and code identity;
skip uses congruence and associativity; keep uses the three whole operator
laws. It derives

```text
N[raw_comp(g,f)] = N[f] ∘ N[g].
```

The [suffix laws](append_composition.lpfragment) and
[reversal compatibility](reverse_composition.lpfragment) preserve the public
vertex order under substitution. The [decoding proof](decode_composition.lpfragment)
uses restricted truncation induction inside the already-set raw codes, before
mapping their equality into the coefficient category. No set truncation is
eliminated arbitrarily into Cat.

The [public proof](public_composition.lpfragment) consequently establishes
composition for all public nonempty face codes, first at the whole coefficient
level and then at the complete level functor for arbitrary C. Neither native
face maps nor their composition are defined by the geometric encoder/decoder.

The [index comparison](index_composition.lpfragment) separately relates public
substitution to the existing categorical composition in SemiDeltaPlus_cat.
The [actual-Hom consumers](controls.lpfragment) use it to read identity and
composition through native_simplex_face_hom on the opposite index, and retain
a changed-vertex negative control. These actual-Hom consumers pass in the coupled scope.

## Current evidence

All focused scopes use SR, warnings, serial execution, 64MiB/file, no-swap
containment and `o=20,v=1024` with explicit 450s/2GiB limits:

- Operator laws: 50 inputs, 166.519s / 374,192 KiB;
  `20261113T102642Z-6221f1f39c45460fa6b8e27e2f7d5ba3`.
- Nonempty raw composition: 54 inputs, 181.803s / 376,400 KiB;
  `20261113T103644Z-f66f7a2fe5944457ace767340eec81ed`.
- Public composition: 58 inputs, 170.981s / 375,576 KiB;
  `20261113T104630Z-b02a4ba0a6fc4716863bc9666ddd5f3e`.

The **169-input** coupled scope passes in **526.884s / 1,656,992 KiB**,
receipt `20261113T105201Z-4fa4ab56e80f4be79c38ee096adaa112`, at the existing
1200s/2GiB aggregate profile. It retains all 158 parent inputs byte-for-byte,
including the earlier native/geometric maps and inverse packages. The native
Ω normal form remains. Warning categories, families, heads and locations
match exactly: 2,899 critical-pair reports and 181 replaceable patterns, with
no parser issue. The first parent import takes 525.91s; new proof/consumer
commands after that are below the 0.5s reporting threshold. This is cumulative
checking cost, not an isolated evaluation benchmark. Defaults and named
resource profiles are unchanged.

## Remaining scope

This is composition on the nonempty part of the existing index. It does not
add the augmented empty level, assemble the whole indexed native family,
or establish native/geometric face compatibility. Geometric coherence,
required degeneracies and production/frontend/final integration retain their
goal obligations. The prior structural coefficient and universality contracts
remain explicit assumptions; this proof adds none.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_composition/replay.py --mode operators
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_composition/replay.py --mode raw-composition
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_composition/replay.py --mode public-composition
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_composition/replay.py --mode composition-integration
```
