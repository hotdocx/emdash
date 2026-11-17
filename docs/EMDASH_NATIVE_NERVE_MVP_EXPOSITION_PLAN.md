# Native nerve MVP exposition continuation

Date: 2026-11-17
Plan-ID: NATIVE-NERVE-MVP-EXPOSITION-V3.2
Status: local book/article MVP update complete; owning checks, visual review and repeat artifact hashes pass; publication and full-goal integration remain open
Parent: [consolidated goal](EMDASH_STRICT_FUNCTOR_DUALITY_FOUNDATIONS_PLAN.md)
Depends-On: [installed native MVP](EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md) and the current frontend checkpoint
Scope: explain the installed face-indexed comparisons; preserve the raw-action and degeneracy obligations

Book draft 0.11.0-dev and overview 0.5.0-dev now describe the installed MVP.
Chapters 28/29, status/glossary/navigation, evidence and architecture metadata
are updated. The book-only work began after frontend checkpoint `ddf405a7`;
article byte bindings changed only after the shared aggregate had finished.
The subsequent focused frontend repair is checkpointed as `9556f808`.
The [exposition qualification](../emdash2/audits/native_nerve_foundations/mvp_exposition/qualification.json)
records exact sources, generated artifacts, reviewed pages and owning gates.
No native theory, renderer or generic checker changed for this update.

## Source boundary

The public entry is `emdash2/emdash3_2_native_nerve_mvp.lp`. The production
manifest and promotion receipts own qualification. This plan is exposition,
not another mathematical interface or authority.

Write M(S,C) for the selected `Functor_oplax_cat S C`. In the book, explain
its strict functor objects and selected oplax transformation profile before
using a mapping-category equivalence. Do not replace it by ordinary
`Functor_cat` merely because its objects have the same description.

The installed levelwise interfaces give actual whole maps and inverse laws:

```text
native_simplex_cat(C,n) ⇄ M(native_join_simplex_shape(n), C)
CubicalLevel_cat(C,n) ⇄ M(nerve_geometric_shape_cat(n), C).
```

The owning sources are `emdash3_2_native_simplex_all_inverse.lp` and
`emdash3_2_native_geometric_all_inverse.lp`. The dimension is an internal Nat
parameter. The geometric cube has terminal shape in degree zero; positive
degrees retain the selected tensor bracketing and coordinate order.

The augmented simplex index counts vertices. The installed
`emdash3_2_native_augmented_simplex_levels.lp` gives terminal native data and
the empty geometric shape at index zero; index succ(n) uses the unaugmented
native n-simplex and its join shape. Keep this offset explicit.

The family and parameter types are:

```text
N□(C), G□(C) : Functor(Op_cat(SemiCubePlus_cat), Cat_cart)
N△(C), G△(C) : Functor(Op_cat(SemiDeltaPlus_cat), Cat_cart)

N□, G□ : Functor(Cat_cart,
                 Functor_cart_cat(Op_cat(SemiCubePlus_cat), Cat_cart))
N△, G△ : Functor(Cat_cart,
                 Functor_cart_cat(Op_cat(SemiDeltaPlus_cat), Cat_cart)).
```

C remains an arbitrary strict ω-category. The Cartesian coefficient profile
restricts the allowed parameter transformations; it does not truncate C to an
ordinary category.

The two `*_indexed_coefficient_inverse.lp` owners supply the whole comparison
packages, including selected inverse data. The whole family/coefficient
owners and their action observations are declared internalization interfaces;
the recursive maps and comparison laws are derived relative to them and the
approved native-arrow η, tensor biclosure, terminal-join universality and
profiled inverse-assembly contracts. Distinguish these roles throughout.

## Implemented scope

1. Update book chapter 28's one-closure/cubical boundary and chapter 29's
   introduction and section 29.10. Preserve the older ordinal construction
   as a distinct result. The new join shapes with M(S,C) do **not** establish
   the tempting ordinary-ordinal `Functor_cat(Delta[n],C)` equivalence.
2. Add a compact explanation of both whole indexed comparisons, their
   coefficient profile, the zero/augmentation convention, and the
   declared-versus-derived boundary. Explain whole maps before observations;
   do not present an object decoder as the equivalence.
3. Synchronize `book/appendices/f-status-and-research.md`, the relevant
   frontmatter/glossary, `book/expansion.json` and `book/evidence.json` with
   actual source and reviewer owners. Existing foundations exposition remains
   accepted; this is not a second foundations rewrite.
4. Update the overview's geometric application/research-boundary account.
   Preserve its separate ordinary-ordinal caveat. Review all bound Arrowgram
   and proof identities before updating `ai_research_overview*` byte pins;
   the materializer now binds this draft exactly; both Arrowgram blocks and
   their proof source are unchanged.
5. Follow book/article metadata and artifact ownership, run the owning
   assembly/check/render/release gates, and inspect the resulting pages.
   Never edit assembled book Markdown or PDFs by hand. This authorizes no
   external publication, push or release.

## Acceptance and retained work

The owning book release passes 190 evidence claims, all 46 source files,
3,260 math spans and the 426-page PDF with 18 embedded fonts. The article
release passes its 17 registry tests, two Arrowgram validations, browser
render checks and 20-page PDF with 14 embedded fonts. Repeat exports match
both final PDF hashes. Changed pages were visually inspected without
clipping, overlap or missing math. Preview processes stopped after export.
The article binding/capability tests pass all 15 cases; current root
typecheck and lint pass. Artifacts remain local drafts; no publication or
distribution-file promotion occurred.

The source text, evidence records, metadata, browser document binding and
generated artifacts must agree. Each new claim must point to an installed
owner and its actual qualification, with the structural assumptions visible.

The result is semicubical and augmented semisimplicial. Neither degeneracy
extension, full raw moving-cell reconstruction, unrestricted coefficient
variation, Kan/Segal/Rezk theory, nor a comparison with all ordinary ordinals
or orientals follows from this exposition update. The first two remain
required parts of the overall goal; the broader theories retain their
existing scope boundaries.
