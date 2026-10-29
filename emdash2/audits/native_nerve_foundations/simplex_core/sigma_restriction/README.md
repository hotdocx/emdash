# Whole Sigma restriction and totalization

Date: 2026-10-29
Status: isolated maps, relative reassembly, action and native graph observations qualified; whole native comparison remains open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact sources, receipts and warning inventory](../verification.json)

## Constructed maps and profiles

The [defined whole maps](restriction.lpfragment) use existing constant-family
coefficient action, fixed precomposition, Sigma hom action and right projection:

```text
restrict : Cart(ΣE,B) → Functord(E,const(B))
totalize : Functord(E,const(B)) → Functor_cat(ΣE,B)
restrict(F) = const(F) ∘ sigma_intro(E).
```

Every ordinary strict F is an object input. The parameter's transformations
are Cartesian; the resulting displayed map stays lax over K. Arbitrary lax
transformations between F's are not silently restricted to strict fibre
transformations. No new coefficient universe, strict-functor wrapper or
blanket Cat-valued strictness rule is introduced.

The maps and component views check without the new Sigma unit. Staging the
existing postcomposition comparison joins the totalization root's value with
sigma_const_target_func; no additional comparison rule is needed for that
view. Identity restriction follows from constant-family functoriality. For
each complete F, the existing whole postcomposition theorem gives

```text
totalize(restrict(F)) ≐ F ∘ totalize(sigma_intro(E)).
```

## Explicit structural Sigma law

The [whole unit](cocone_unit.lpfragment) adds the source-generation contract

```text
totalize(sigma_intro(E)) ≐ id_(ΣE).
```

This is an explicit **structural introduction/recursion law**, not a theorem
derived solely from point observations. Before it was installed, the exact
whole statement failed in receipt
`20261029T212437Z-3a4f6304c1164cb28528e0d761d7c4f4`; earlier object and Sigma-arrow
computations were already checked. The rule retains both runtime heads,
constrains the actual base/family/total and recognizes only the canonical
introduction. The normalized constant-family/Product instance passes, while
an arbitrary displayed map is rejected. It does not identify all Pi sections
with displayed functors or state a nerve inverse.

Relative to this law, the [reassembly](reassembly.lpfragment) derives
R(restrict(F))≐F for each **whole Sigma-source functor**, including the actual
root-map values. The [action checks](action.lpfragment) retain F's original
base transport through a typed comparison and its fibre-arrow action by
runtime computation. Operational maps take no equality-proof arguments.

This is not yet the stronger internal parameter-operator equality
R∘restrict≐Functor_cart_include. Its [direct proof attempt](operator_pending.lpfragment)
fails at the whole operator reduction; the subsequent inclusion declaration
was not reached. The target would be inclusion between different mapping
profiles, not an identity or equivalence of those categories. That additional
operator comparison is not a prerequisite for the native fixed-map reflection.

## Actual native graph consumer

The [public graph view](graph_public.lpfragment) is a defined alias at the
existing protected comma-graph owner. Replay appends it to the source-pinned
owner, without duplicating or modifying that algorithm.
The [native instance](native_restriction.lpfragment) sets

```text
E_C : O(C) → Cat_cart
S_C = Σ E_C,                    N(C) = O(S_C)
G_C = the actual native graph of the original universal transformation
G_Cᴼ : S_C → S_C
κ_C = restrict(G_Cᴼ) : E_C ⇒ const(S_C).
```

Its precise remaining comparison is

```text
NativeSigmaRestrictionComparison(C)
  = (κ_C ≐ sigma_intro(E_C)).
```

The proof-only reflection helper derives G_C≐id_N(C) **if** that comparison
is provided. No operational nerve map takes this premise, and no inhabitant
is supplied. The [actual reflexivity attempt](native_comparison_pending.lpfragment)
still fails, so neither this helper nor the structural Sigma unit closes the
walking inverse. The original whole graph-to-totalization route remains
recorded separately; the two section classifiers are not identified here.

The [native observations](native_controls.lpfragment) pass: the actual graph
recovers the original edge object and the original whole square, including
its noninvertible filler. These observations do not replace the remaining
whole restriction or moving-higher-action comparison. Next inspect the
canonical universal transformation's whole intrinsic action and compare the
native restriction with Sigma introduction; do not repeat the unchanged
reflexivity attempt or declare the wanted inverse as a new rule.

## Evidence and replay

- Maps: 85.953s, receipt `20261029T210940Z-12a4f9be39844e20b042e90065980fec`.
- Generic reassembly/action: 21 inputs, 73.635s / 197,084 KiB, receipt
  `20261029T213101Z-2e54390fed664053b66102e7f9dec596`.
- Coupled integration with both recursive simplex maps and actual fillers:
  **139 inputs, 161.493s / 1,398,556 KiB**, receipt
  `20261029T220733Z-428f5c9a1b784deeabec6c57580d39eb`.
- Native interface and object/square controls: **29 inputs, 73.931s /
  199,364 KiB**, receipt `20261029T224548Z-08ba4a584ba24fe18e418bbedf4778a4`.

The focused source-unit extension has exactly unchanged mapped warning
counts, locations, term heads, rule families and parser status against its
before-unit scope. The full integration has 2,604 critical-pair reports and
181 replaceable patterns; four additional Odd/Even composition reports occur
with changed import order. No runtime rule is added in this tranche, and
there is no parser issue. This is not a global confluence qualification.

Use parent `replay.py --mode sigma-restriction-integration` for the coupled
300s/2GiB scope or `--mode sigma-native-restriction-controls` for the focused
180s/2GiB native consumer. The direct component, no-unit, whole-operator and
native-comparison failures have separate replay modes. `--assemble-only`
checks exact input identity, including guarded public-owner appends.
Subject reduction, serialization, file limits and no swap remain enabled;
no production source, main branch, default resource limit or frontend profile
is changed. Working package:
`emdash2/tmp/probes/native_nerve_foundations/simplex-core-uj3f9ox2`.

Reference boundary: the [arXiv abstract](https://arxiv.org/abs/2503.08832)
describes Ara–Guetta's comma/Grothendieck functoriality work for strict
omega-categories. The v1 HTML retrieval failed here. No theorem from that
reference is used to certify the new structural Sigma law or its exact
higher profile; no bibliography version is silently replaced.
