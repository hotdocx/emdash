# Augmented simplex action on the coefficient category

Status: qualified non-library coefficient action and whole face naturality, 2026-11-13; whole nerve covariance remains open.
Parent: [fixed-C whole family package](../family_assembly/README.md).

The admitted coefficient is Cat_cart. A parameter F:A→B is an ordinary
public strict functor. The whole parameter category Cart(A,B) retains its
strict transformations, which may have noninvertible components. This is
not a claim about arbitrary lax transformations between coefficient functors.

## Preserve the existing level types

The literal functor-valued Nat recursion is retained as
`native_augmented_coeff_reference`. At an unknown vertex count m, its action
does not type directly at the existing `native_augmented_simplex_cat C m`
presentation; the negative typing control records this boundary. Constructor
cases still type at their original positive levels.

The named coefficient head has actual zero/successor recursion and projection
rules to the original level categories and whole parameter-map functors.
Its equality with the complete literal functor-valued reference is derived
by Nat induction. It is not an unconditional unfolding alias or a new
operational category-equality cast. The parameter-map functors themselves use
the old positive whole actions and a constant identity action at length zero.
Their point maps are ordinary applications of those whole functors.

The independent identity/composition proofs use Nat cases and the old positive
coefficients. They do not use the new coefficient's generic functor laws.
The second route through the named coefficient is checked separately.

The level interface, including the typing boundary, constructor recovery,
whole semantic reference and changed-parameter control, passes in 559.653s:
`20261113T222851Z-ae6c2e4efd774e97808787e2cbb6951d` (231 inputs, 1200s/2GiB).

## Whole coefficient faces

Both native and geometric faces are constructed as actual StrictTransfor
values between the whole level coefficients. Empty boundaries use the
existing strict terminal map and geometric shape restriction. Positive
boundaries use the old coefficient faces. Whole component paths recover the
original independent face functors at all vertex counts.

For each face f, the two naturality boundaries are compared as complete
functors

```text
Cart(A,B) → Cart(N_A(n),N_B(p))
Cart(A,B) → Cart(G_A(n),G_B(p)).
```

These comparisons use the existing strict-transformation whole Hom views,
not objectwise extensionality on Cart(A,B). They retain action on the
parameter transformations as well as on the functor F. The corresponding
fixed-F square is a projection of the whole comparison.

The scoped negative control rejects the same post/left reading for an
arbitrary unclassified lax transformation. A second control retains the
actual face rather than identifying the two vertices.

## Qualification boundary

The first complete scope reaches the constant-terminal component comparison
and rejects direct reflexivity between its constant-functor presentation and
the identity (573.925s;
`20261113T224839Z-851406fc48b74160bcc0a0d01aafbfc3`). The exact earlier
component source remains replayable. The revised native empty-target branch
uses the existing whole terminal-valued comparison, without changing the
face maps, the strict coefficient map, or any rewrite rule.

The revised **238-input scope passes in 402.969s / 1,396,228 KiB**:
`20261113T230533Z-e5c3df90deb44942bf88092e5267e277`.
All 229 parent inputs are retained byte-for-byte, including the original Ω
higher-data readback. Whole coefficient face components, complete parameter
Hom naturality, its fixed-F projection, independent Nat identity/composition
proofs and the profile/changed-face controls all pass.

The parent import takes 402.24s. The remaining coefficient proofs and controls
finish in less than one second; no new non-import command exceeds the 0.5s
reporting threshold. The existing 1200s/2GiB profile preserves subject
reduction, warnings, serial execution, file limits and no-swap containment.
Defaults and tooling are unchanged.

The [warning review](warning_review.json) matches the level-only scope exactly
and retains every parent warning. The new recursion/projection interface adds
six zero/successor projection-overlap reports and nine identity-presentation
reports, for 2,928 critical pairs and 181 replaceable patterns overall. The
constructor recoveries, whole semantic reference, independently derived map
laws and actual consumers qualify their typed comparison boundary. No guard
is added merely to suppress untyped reports, and no runtime identity fold or
new unifier is introduced. This is not a global confluence certificate.

[Verification](verification.json) pins all sources and receipts. The
[replayer](replay.py) supports the level, complete, and earlier failed scopes:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/coefficient_actions/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/coefficient_actions/replay.py
python3 emdash2/audits/native_nerve_foundations/simplex_core/coefficient_actions/replay.py --mode levels
python3 emdash2/audits/native_nerve_foundations/simplex_core/coefficient_actions/replay.py --mode before-terminal-component
```

The last mode deliberately reproduces the earlier reflexivity failure.
Production sources and registry membership remain unchanged.

This is the coefficient/action layer, not yet a functor of whole nerves in C
or whole coefficient naturality of their inverse package. Cubical reuse,
remaining actual-action checks, required degeneracies and production/frontend
integration remain open.
