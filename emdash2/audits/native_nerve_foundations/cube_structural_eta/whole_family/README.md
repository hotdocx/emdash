# Whole geometric semicubical family

Date: 2026-11-13
Status: qualified non-library whole family; comparison objects and inverse packaging remain open
Parent: [independently reviewed index-Hom comparison](../review_2026_11_12/README.md)
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Interface and trust boundary

The [whole owner](family.lpfragment) follows the architecture of the existing
`semicubical_nerve_func`, with J = Op_cat(SemiCubePlus_cat):

```text
G(C) : J → Cat_cart
G(C)[n] ↪ nerve_geometric_cube_cat(C,n).
```

This is a declared structural internalization of the previously independent
geometric levels and face maps. It is not a derived functor-introduction
theorem. One explicit defining observation relates its generic arrow action
to the independent geometric restriction:

```text
G(C)[f] = geometric_cube_face_func(f).
```

As in the native nerve, this is a proof-time observation, not a runtime
arrow fold competing with strict generic identity/composition. The independent
face maps already have their own derived identity/composition laws. Neither
encoder nor decoder occurs in the definition or observation of G. The
internalization takes no path, commuting-square proof, chosen inverse or
natural-transformation profile as an argument.

The ordinary Cat_cart coefficient is appropriate for this index: its Homs
are Path categories of set-valued codes. No strict naturality condition is
imposed on arbitrary base transformations in the ambient category C.

## Derived whole action and comparison

The reviewed discrete-source reconstruction derives

```text
G₁(n,p) = geometric_cube_face_hom(C,n,p)
  : J(n,p) → Cart(Gₙ,Gₚ).
```

Using that path and the previously derived comparisons now gives

```text
pre(Dₙ) ∘ N₁(n,p) = post(Dₚ) ∘ G₁(n,p)
post(Eₚ) ∘ N₁(n,p) = pre(Eₙ) ∘ G₁(n,p).
```

Here N and G are both actual whole-family functors; D and E remain the
original levelwise decoder and encoder. These equations compare complete
functors on each index Hom, for arbitrary internal n,p and arbitrary ambient
ω-category C. The proofs are definitions using the retained Hom comparisons
and congruence, not new nerve-comparison constants.

This advances the geometric-family side of the previous open boundary. It
does not yet construct a transformation between N and G or prove its inverse
laws as a whole transformation. In particular, it does not declare an opaque
StrictTransfor or an equivalence solely to package the known components.

## Validation

The coupled target retains the full reviewed 246-input scope and adds the
family and its integration target. The candidate has one object β clause at
its semantic owner and no new unification clause. Controls reject a competing
runtime arrow fold and replacement of the independent action by an unrelated
functor. The inherited consumers retain both original inverse laws, all-word
comparisons, directed higher data and the arbitrary-directed-source guard.

The **248-input coupled scope passes in 353.445 seconds / 1,624,992 KiB**,
receipt `20261113T014228Z-6979928c36af4273a49d62a1acb01045`. All 246 parent inputs are unchanged.
The native Ω and modification normal forms remain. Warning categories,
families, heads and locations match the reviewed parent exactly: 2,932
critical-pair reports and 181 replaceable patterns, with no parser issue.
New commands remain below the 0.5-second reporting threshold; this is not a
confluence certificate. A guarded parse and exact replay assembly also pass.

The existing explicit 1200s/4GiB scope is retained, with SR, warnings,
`o=20,v=1024`, serial execution, 64MiB files and no swap. Host available memory
before launch was 13,616 MiB. Defaults and named profiles are unchanged.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-whole-family-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-whole-family-integration
```

## Next boundary

The subsequent [comparison-constructor slice](../comparison_roots/README.md)
qualifies the component/Hom projection interface recommended below. Its
whole inverse equations remain open.

Assemble the comparison objects with the original components and a justified
whole action/profile, then obtain the inverse package without adding a
nerve-equivalence axiom. Coefficient variation, simplicial same-index coherence,
required degeneracies, the raw framing diagnostic and production/frontend/final
integration remain open. This is a non-library audit, not promotion.
