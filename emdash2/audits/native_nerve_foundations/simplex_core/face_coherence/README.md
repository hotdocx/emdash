# Native simplex identity and coefficient unit coherence

Date: 2026-11-13
Status: qualified non-library native identity and coefficient endpoint-unit/triangle coherence; full composition and promotion open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [whole native face recursion](../face_recursion/README.md)

Current continuation: [all-word native composition](../face_composition/README.md)
now derives the operator laws below and composition for every nonempty public
face pair, including actual categorical-index Hom observations.

## Derived identity without new endpoint-unit agreements

The [word proof](identity_words.lpfragment) uses the existing indexed raw
codes, internal Nat recursion and restricted set-truncation induction. It
proves that decoding a public all-keep word gives the raw all-keep word, and
that reversal fixes it. Restricted elimination stays inside the classified
set of raw codes; only afterward is equality mapped into the coefficient
category.

The [native identity proof](native_identity.lpfragment) uses the existing
strict functor law of the Step operator. It derives both the whole coefficient
identity and its component at arbitrary C and internal n:

```text
native_face_coeff(id_(n+1)) = id_(N_n)
native_face_func(C,id_(n+1)) = id_(NS_n(C)).
```

No new runtime identity, operator, or equality argument is added. This proof
uses the already selected Step(id)/native-arrow agreement but does not use
the two endpoint-unit views proposed below.

## Endpoint-unit boundary

The [before-mode](unit_baseline.lpfragment) verifies that the existing two
component projections agree with the old native arrow target/source maps.
It also rejects typed reflexivity for their whole coefficient comparisons.
That is a measured missing computation/proof-time view, not a theorem that
no derivation is possible from the older theory.

The [two qualified unit views](unit_views.lpfragment) compare only the
identity-coefficient instances with their old named target/source owners.
These are explicit whole constructor coherences, not conclusions from the
component observations. They preserve all runtime owners and do not add
arbitrary component extensionality, a nerve inverse, or proof payloads to maps.
They are inserted at the coefficient owner before the recursive face consumers.

The [whole triangle laws](triangle_coefficients.lpfragment) are derived from
the earlier generic deletion/apex naturality paths and these views. They
compare the two composites selecting each of the three vertices as whole
coefficient maps, with an actual whole-triangle functor observation. The
[unit controls](units.lpfragment) reject source/target swaps and arbitrary H.
The selected component checks are an exact prefix of the before-mode; their
mutually exclusive module entry points keep the old negative controls intact.

## Current evidence and remaining work

The baseline and identity proof pass together in 169.320s at 450s/2GiB,
receipt `20261113T093809Z-7c251e8ea9134c7692dee063389360e7` (48 inputs,
371,844 KiB). The selected endpoint-unit/triangle scope passes in 190.075s /
373,764 KiB at the same 450s/2GiB limits, receipt
`20261113T095237Z-3ee80331fadb493f815d33a05d7c28b2`. The first failed attempt
was a malformed negative test, corrected to check term typing at a well-formed
target. The second exposed that automatic unification did not apply a unit
view inside a composite. Explicit `eq_ap`/`eq_trans` handles that replacement;
no composite-specific comparison rule was added. The 158-input coupled source also passes in **548.117s / 1,618,628 KiB**,
receipt `20261113T095907Z-3e2690ce3efd4b97966d976c4338f507`. It uses explicit
1200s/2GiB headroom: the preceding 152-input run took 853.248s at 900s/2GiB.
This extends only the time bound, preserving memory, SR, warnings, serial
execution, 64MiB/file, no-swap containment and `o=20,v=1024`. Defaults and
named profiles are unchanged.

All 152 parent inputs are retained; only the copied coefficient interface
receives the two owner-position views. Warning categories, families, heads
and locations match exactly: 2,899 critical-pair reports and 181 replaceable
patterns, with no parser issue. The original native Ω normal form remains.
The first parent import takes 547.02s of the combined run; this is cumulative
dependency checking, not a 548-second identity-face evaluation. No extra
compound-composition unifier or runtime rule was added. Full face composition,
native/geometric compatibility, augmentation and whole indexed assembly remain
open. This is non-library audit work; production owners and historical replays
are unchanged.

## Next composition proof basis

Write d_n for the first-face coefficient, a_n for the first-vertex
coefficient, and keep for the existing lifted face map. Before indexed word
induction, qualify these whole coefficient equations for arbitrary dimensions:

```text
keep(V ∘ U) = keep(V) ∘ keep(U)
d_p ∘ keep(U) = U ∘ d_n        for U : N_n → N_p
a_p ∘ keep(U) = a_n           for U : N_n → N_p.
```

The positive-dimensional branches use Step functoriality and the existing
operator naturality paths. Zero branches use the two endpoint-unit paths via
explicit congruence. These are the next proof obligations, not additional
axioms or current claims. Then reuse dependent case analysis of the existing
indexed word grammar, reversal/substitution compatibility and restricted
public-code decoding. No second face syntax or dimension-equality payload is
needed by that proposed route.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_coherence/replay.py --mode identity-baseline
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_coherence/replay.py --mode endpoint-units
python3 emdash2/audits/native_nerve_foundations/simplex_core/face_coherence/replay.py --mode coherence-integration
```

The baseline has no endpoint-unit views and retains its two whole negative
controls. The selected modes insert the views before the original recursive
face consumers. The manifest preserves both proof boundaries, exact inputs,
failed diagnostic receipts and the retained higher-data normal form.
