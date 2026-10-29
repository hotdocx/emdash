# Whole exchange target-naturality and constant diagrams

Date: 2026-10-29
Status: qualified isolated source/base-family comparison and constant-diagram readback; constant-apex equation and final join assembly remain open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact source snapshots and receipts](../verification.json)
Predecessor: [whole cocone/coefficient projection](../cocone_projection/README.md)

This tranche carries the predecessor's actual native source-diagram
comparison through whole mixed exchange. It also constructs constant oplax
diagrams using that exchange and recovers their whole parameter functor.
The operational maps acquire no equality-proof arguments. Production is unchanged.

## Whole exchange compatibility

Write L_S(C)=Functor_cat(S,C) and G_S(C)=Functor_oplax_cat(S,C).
For D:K→G_S(A), mixed exchange gives ex(D):S→L_K(A).
For a strict F:A→B, the [derived target law](exchange_target.lpfragment) is

```text
post_K(F) ∘ ex(D) ≐ ex(G_S(F) ∘ D).
```

One [structural whole comparison](evaluation_view.lpfragment) supplies
target-naturality of the existing primitive mixed evaluator. It uses the
actual OddDual/pre/postcomposition heads, preserves the opposite
transformation profile and retains every original map. It is not claimed
to follow from earlier point projections alone.

The rest is derived. [Fixed pre/postcomposition interchange](fixed_interchange.lpfragment)
comes from the existing rigid Hom action, its one-endpoint comparisons and
whole composition law. No new interchange rule is added. OddDual transports
the evaluator comparison to its other profile; fixed interchange and
precomposition then give the displayed formula for arbitrary whole D.

The actual join-source family now satisfies

```text
native_join_source_family(S,C)
  ≐ ex(native_negative_base_diagram(T(C),S,PathOut_C)).
```

Both sides are whole functors S→Functor_cat(X_(S,C),C). Explicit proof
endpoints resolve the nested duality constraints encountered in the first
application. No additional category-duality comparison is introduced.

## Constant diagrams through exchange

Use the other profile of the existing exchange to define

```text
Δˣ_S(C) = ex_lax(const_S(id_C)) : C → G_S(C).
```

For every whole F:K→C, the [readback](constant_diagrams.lpfragment) proves

```text
ex(Δˣ_S(C) ∘ F) ≐ const_S(F).
```

This retains the complete parameter functor and therefore its higher action.
A fixed shape point recovers that whole F; changing F to an unrelated G is
rejected. The same-order dependency replay checks this constructor and fixed
interchange **without** the new evaluator target-naturality view.

The construction uses the installed round trip for each complete diagram;
it does not establish the separate whole internal mapping-functor inverse.
It also does not silently identify Δˣ with the earlier OddDual/Cartesian
weakening presentation. That earlier candidate and its pending comparison
remain available in the predecessor audit.

## Qualification and remaining assembly

The combined **64-input** check passes with subject reduction in **67.257s /
349,688 KiB**. The 62-input same-order baseline passes in 64.517s. Both have
2,443 critical-pair and 181 replaceable-variable warnings, with unchanged
mapped locations, term heads and rule families and no parser issues.
The explicit 180s/2GiB profile, serial guard, file cap and existing GC setting
remain unchanged; serial-guard deferrals did not launch checkers.

The identity specialization stages the existing fapp1_id_path through the
actual Cat_cart_include view. This resolves the Cartesian/ordinary identity
presentation without a new runtime identity rule. Negative controls retain
the chosen target functor, original parameter diagram and both fixed
whiskering operands. The preceding nonidentity base, filler and diagram
controls also pass.

The next required [whole equation](base_constant_pending.lpfragment) is

```text
native_join_base_family(S,C)
  ≐ const_S(native_join_apex_func(S,C)).
```

The source-to-base-family comparison is proved; this base-to-constant-apex
comparison is still required before forming the canonical PathOut diagram
and final join realizer. Direct reflexivity still fails at this whole equation.
The new constant-diagram readback provides a
sufficient route if the negative base diagram can be identified with
Δˣ followed by its actual base projection. No such identification or nerve
inverse is supplied as an input. Inverse/index and promotion gates remain open.

Use the parent replay with `exchange-target-core`,
`exchange-target-dependencies`, `exchange-target-omission`,
`exchange-target-before`, or `exchange-base-constant-pending`.
The manifest distinguishes passing scopes, expected omissions, earlier
inference failures and the remaining whole equation.
