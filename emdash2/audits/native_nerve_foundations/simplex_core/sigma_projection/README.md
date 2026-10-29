# Whole Sigma projection support for the join successor

Date: 2026-10-29
Status: qualified non-library candidate; whole source/apex assembly remains open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [source-pinned replay and receipts](../verification.json)

This tranche advances the [whole join-successor construction](../join_successor/README.md)
through generic Sigma operations. It does not declare a nerve inverse or
add equality proofs to operational inputs. Production sources are unchanged.

## Whole comparisons now available

Write π_E:ΣE→K, i_E,k:E[k]→ΣE for the existing primitive introduction,
and T_E(U):ΣE→B for constant-target elimination of U:E⇒const(B).
For a strict F:A→B, the derived postcomposition comparison is

```text
T_E(const(F) ∘ U) ≐ F ∘ T_E(U).
```

U remains a general admitted lax displayed map. The proof stages the existing
constant-target projection view and uses strict composition of Sigma_func.
It reuses the previously qualified constant-map totalization clause; no
additional comparison cell is supplied.

One new **structural** owner internalizes Sigma introduction in its Cartesian
family parameter:

```text
L_K = Cart(K,Cat_cart)
I_K : L_K → Catd_cat(K)                  ordinary inclusion
B_K = const_K ∘ Sigma_coeff_func(K)      : L_K → Catd_cat(K)

native_sigma_intro_family(K) : StrictTransfor(I_K,B_K)
component at E = sigma_intro_transf(E).
```

This asserts strict naturality in Cartesian family maps E→D. Its component
at E remains lax across K and retains the original Sigma transport cell.
The component clause is essential: omitting it makes the derived naturality
consumer fail. This whole profile is not claimed to follow from previously
checked object clauses alone.

The profile gives a whole component equation for each Cartesian U:E→D:

```text
Σ(U) ∘ i_E,k ≐ i_D,k ∘ U[k].
```

Applying the existing terminal family map derives

```text
π_E ∘ i_E,k ≐ const_k.
```

The proof uses the actual equivalence between terminal-valued functors to
compare opaque Terminal_func with the relevant constant functor. It adds no
terminal eta or whole Sigma eta rule. The separately defined
sigma_fibre_inclusion_func already has an independent projection proof.
Total duality then derives the negative-total projection comparison and
the actual native join apex restricted to its **whole diagram fibre**:

```text
A_(S,C) ∘ i_x : G_S(PathOut_C(x)) → C
A_(S,C) ∘ i_x ≐ const_x.
```

These are proof-time observations. They do not replace the still required
comparison between the whole S-indexed source family and const(A_(S,C)).

## Computation and overlap review

For a constant family, Sigma_cat(K,const(A)) reduces to Product_cat(K,A).
The existing constructor projection clause has a literal Sigma source guard,
so it misses that reduced presentation. The selected refinement repeats just
that constructor-visible clause with the surviving product source guard.
It preserves the whole Sigma projection and its first-Hom head. Whole Hom
application and capped next-Hom observation retain the original base arrow
and 2-cell; unrelated cells and an identity substituted for a base loop are
rejected.

An earlier broader candidate folded the first Hom to a product projection
and projected arbitrary arrows directly. Its positive tests passed, but even
after source/target guards it introduced four additional critical-pair peaks:
the arbitrary-endpoint arrow constructor, recursive next Hom, Sigma-map cut
and base-change cut. That candidate is **unselected**. Its positive checks
are not confluence evidence. The narrow selected rule preserves all mapped
baseline warning locations, heads, families and counts.

## Qualification and replay

The combined **53-input** scope passes with subject reduction in **63.185s /
326,196 KiB**, with the explicit 180s/2GiB profile, serial execution and the
existing GC setting. Its same-order 48-input baseline took 61.131s /
325,692 KiB. Both report 2,443 critical-pair and 181 replaceable-variable
warnings, with no parser issues and no mapped inventory change. This is
bounded consumer qualification, not a confluence certificate.

From the repository root, use the parent replay with these modes:

- `sigma-projection-core`: selected whole proofs, computation and controls.
- `sigma-projection-dependencies`: existing owners in matching import order.
- `sigma-intro-family-omission`: expected failure without the root component clause.
- `sigma-source-apex-pending`: the earlier unsuccessful direct whole source/apex reflexivity attempt.
- `sigma-projection-before-constant`: passing whole proofs before the narrow runtime refinement; its loop observation uses sigma_Fst.
- `sigma-projection-broad`: passing but unselected broader projection experiment, with the four additional peaks above.

`defined_fibre_projection.lpfragment` is the passing independent proof.
`direct_intro_projection_pending.lpfragment` preserves the earlier failed
reflexivity attempt; the selected derivation supersedes that attempted proof,
so the equation itself is no longer an open obligation. `dependencies.lpfragment`
retains the initial baseline import order; `order_dependencies.lpfragment`
owns the matching warning baseline. Historical failures and intermediate
receipts remain separately classified in the manifest.

Next use these generic whole comparisons to assemble the source/apex boundary,
the canonical PathOut diagram and the parameterized join cone. The final
realizer, its inverse/index laws and production promotion remain unfinished.
