# Book Style And Evidence Contract

This file governs prose written for **Volume 0** (*Functorial Type Theory:
Univalent Foundations for Mathematics*) and downstream volumes of the `endash`
monograph series. Kernel-development policy remains in `endash/AGENTS.md` and
the root `AGENTS.md`.

## Voice

- Lead with a mathematical question, construction, or theorem.
- Use mathematical notation in the main line and place `endash` module/symbol
  identifiers in compact formal-status notes or fenced literate ```` ```en ````
  blocks.
- Explain why a construction is needed before cataloguing its components.
- Treat directionality as mathematical content, especially when comparison
  with homotopy type theory might otherwise import invertibility silently.
- Do not call the current calculus a complete weak omega-category metatheory or
  a global confluence/canonicity proof for arbitrary future extensions.

## Formal Status

Every theorem-like claim has exactly one status:

- **Checked:** an active `0`-axiom `endash` declaration and an independent
  `endash/tests/*.test.ts` reviewer establish the stated interface.
- **Formal consequence:** the claim follows from named checked `0`-axiom
  premises.
- **Mathematical development:** free-form theory with explicit prerequisites
  and a stated formalization target.
- **Research boundary:** conjectural or deliberately outside the current
  kernel/library scope, with zero purported proof owners.

Use a block of the following form near the claim:

```markdown
<!-- evidence:WE-HOM-NAT-CARRIER -->

> **Formal status — checked.** Evidence `WE-HOM-NAT-CARRIER`.
```

The evidence register (`evidence.json`) is machine-verified traceability
metadata, not a substitute for readable mathematical prose.

## WalkingEnd Boundary

- Keep the opaque directed HIT `WalkingEnd.Cat` separate from concrete `Nat` or
  `List Unit` models.
- Construct and explain the directed normalization cell before using
  hom-discreteness to extract equality.
- Do not add inverse powers, predecessor action, or group cancellation to the
  directed `WalkingEnd` argument; reserve inverse powers for `Circle` and
  `Groupoidify(WalkingEnd) ≃ Circle` (Chapter 27).

## HoTT Adaptation And Attribution

Before adapting a passage from the HoTT Book:

1. add an entry to `references/third-party-sources.json` identifying the source
   file, section or label, and adaptation type;
2. retain the pinned source revision;
3. make the adaptation and directionality changes clear;
4. preserve the attribution and ShareAlike notice in `CREDITS.md`;
5. do not paste upstream text into a source file while the provenance entry is
   absent.

## Notation And Source Mechanics

- Each source file begins with one stable explicit HTML anchor (`<a id="..."></a>`).
- Use title case consistently for chapter and numbered section headings.
- Link to stable anchors or `@vol0[...]` / `@vol1[...]` cross-volume tags,
  never generated line numbers.
- Do not hand-edit generated HTML/SVG files under `dist/books/`.
- Run `node endash/dist/endash-cli.cjs book check` after changing prose,
  `<!-- evidence:... -->` tags, or ```` ```en ```` blocks.
