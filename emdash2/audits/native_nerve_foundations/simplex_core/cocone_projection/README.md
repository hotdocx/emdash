# Whole base cocone and coefficient projection

Date: 2026-10-29
Status: qualified isolated whole comparisons; constant base diagram and final join assembly remain open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact source snapshots and receipts](../verification.json)
Predecessor: [whole fibre projection support](../sigma_projection/README.md)

This tranche advances from fixed-fibre projection to a comparison of the
whole Sigma cocone. The base variable and all its arrow action remain
internal. It then projects the actual positive and negative coefficient-total
maps, including the canonical native join diagram. Production is unchanged.

## Whole base cocone

For E:K→Cat_cart write σ_E:E⇒const(ΣE) for the existing introduction,
π_E:ΣE→K for the base projection, t_E:E⇒const(1) for terminal weakening,
and Γ_K(F) for the constant family map induced by F. The existing constant
section comparison regards id_K as a section const(1)⇒const(K).

The [derived whole equation](base_cocone.lpfragment) is

```text
Γ_K(π_E) ∘ σ_E ≐ id_K ∘ t_E.
```

It is an equality of objects in the complete displayed-map category
Functord_cat(K,E,const(K)), rather than separate equations at each k or u.
The proof applies the predecessor's structural Cartesian-family naturality
of introduction to the actual terminal family map, then uses the canonical
terminal-family introduction. Its base comparison still carries p for a
nonidentity base arrow p; it has not become strictly natural across K.

The [terminal-family derivation](terminal_intro.lpfragment) compares its
ordinary functor with the graph `(id_K,const(*))`, then projects that graph.
A defined identity view stages the existing constant-section classifier
before the product target normalizes. Explicit proof endpoints resolve the
initial inference failure; no new classifier primitive is introduced.

## Projecting the actual coefficient totals

For H:Cat_cart→Cat_cart, H_* denotes existing fixed postwhiskering on
displayed maps. The previously constructed map is

```text
κ_H(E) = T_(H∘E)(H_*(σ_E)) : Σ(H∘E) → H(ΣE),
```

where T is the existing constant-target Sigma elimination. The
[coefficient projection proof](coefficient_projection.lpfragment) derives

```text
H[π_E] ∘ κ_H(E) ≐ T_(H∘E)(H_*(id_K ∘ t_E)).
```

This uses the actual κ, not a replacement map chosen to satisfy the equation.
The displayed/ordinary composition comparison was already installed; staging
it before inserting the whiskered maps avoids an unnecessary new rule.

The [negative projection proof](negative_projection.lpfragment) transports
this equation using the existing Cartesian diagram-duality naturality root.
With O=TotalOp_cat, R=CoAbove2_cat, T=Op_cat and G_S(C)=Functor_oplax_cat(S,C),

```text
S⁻_K(E) = O(Σ_(R K) TotalOp_catd(E))
π⁻_E    : S⁻_K(E) → T(K)
κ⁻_(S,E): S⁻_K(G_S∘E) → G_S(S⁻_K(E))

G_S[π⁻_E] ∘ κ⁻_(S,E) ≐ b⁻_(S,E).
```

b⁻ is an explicit composite of the coefficient base-cocone total, the
existing family-duality Sigma map and actual total-duality functors. Its
definition has no proof argument. The generic transport lemma consumes an
equation only to prove another equation; it is not an operational map.

At K=T(C), E=PathOut_cat_func(C), the
[coupled consumer](qualification.lpfragment) proves this for the actual
cubical_src_func and native_join_arrow_diagram. This is a whole comparison
before exchanging the diagram and parameter variables.

## Structural views and retained computation

Five whole **proof-time** constructor comparisons are explicit structural
inputs to these derivations:

- product projection of an actual product-valued functor;
- constant-family Sigma projection versus its product projection;
- terminal-family Sigma introduction versus the graph of id_K;
- fixed postcomposition under the existing constant-section/functor comparison;
- fixed postwhiskering of a literal constant strict transformation.

These are not claimed to follow from the old point projections alone. They
retain the existing runtime heads, every actual map and the selected base.
No arbitrary transformation becomes strict and no Sigma reconstruction or
nerve inverse is postulated. Controls reject a changed product map, wrong
projection, changed terminal-introduction graph, changed postcomposer,
changed coefficient image and collapse of the original base loop to identity.
The preceding first/next-Hom and diagram noncollapse consumers also pass.

The generic coefficient-total declarations are reused with their unrelated
native-arrow qualification import/consumer excluded from this isolated scope.
The original owner remains unchanged; its older qualifications are not
silently upgraded by this replay.

## Qualification and remaining equation

The combined **59-input** scope passes with subject reduction in **53.794s /
331,024 KiB**. Its 55-input dependency baseline passes in 69.087s. Both have
2,443 critical-pair and 181 replaceable-variable warnings, with identical
mapped locations, heads and families and no parser issues. The explicit
180s/2GiB profile, serial execution, file cap and existing GC setting remain
unchanged. This is bounded qualification, not a confluence certificate.

The remaining [constant-diagram equation](constant_diagram_pending.lpfragment)
is now explicit:

```text
b⁻_(S,E) ≐ Δ_S(T(K)) ∘ π⁻_(G_S∘E),
```

where Δ is the defined constant-oplax-diagram functor. Direct reflexivity
still fails at this whole equation. Whole target-naturality of mixed exchange
must also identify the two source-family presentations. These are the next
assembly steps before the canonical PathOut diagram and final join realizer;
pointwise agreement does not replace them. Inverse/index laws and production
promotion remain separate required obligations.

Use the parent replay with `cocone-projection-core`,
`cocone-projection-dependencies`, `cocone-whisker-omission`,
`cocone-terminal-before`, or `cocone-base-constant-pending`. The last three
retain expected failures at their recorded boundaries. Exact historical
attempts and their dispositions are in the manifest.
