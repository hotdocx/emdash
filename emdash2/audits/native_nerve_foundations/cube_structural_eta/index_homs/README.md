# Cubical comparison on the complete index Homs

Date: 2026-11-12
Status: qualified non-library whole Hom-parameter comparison; whole family maps and inverse packaging remain open
Parent: [all-word geometric/native comparisons](../first_axis/README.md)
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

Independent review, 2026-11-13 UTC: [dispositions and corrected reconstruction](../review_2026_11_12/README.md).
The selected continuation derives extensionality from actual PathLift eta.
Historical modes below retain their original pins; raw intrinsic-laxity
framing and whole comparison/inverse assembly remain open.

## Actual owners and result

Let J=Op_cat(SemiCubePlus_cat), Nₙ=the native level, Gₙ=the independent
geometric level, Dₙ=the original decoder and Eₙ=the original encoder. The
[new comparisons](actual_homs.lpfragment) are equalities of whole functors:

```text
pre(Dₙ) ∘ N₁(n,p) = post(Dₚ) ∘ G₁(n,p)
  : J(n,p) → Cart(Gₙ,Nₚ)

post(Eₚ) ∘ N₁(n,p) = pre(Eₙ) ∘ G₁(n,p)
  : J(n,p) → Cart(Nₙ,Gₚ).
```

N₁ is the actual `fapp1_func` of `semicubical_nerve_func(C)`. G₁ is the
existing independent `geometric_cube_face_hom(C,n,p)`. The comparisons use
actual Cartesian pre/postwhiskering, rather than replacing those operators
by a separately named code-function lift. All internal n,p and all ambient
ω-categories C are retained. The whole unrelated-functor control rejects
replacing a right-hand side by an arbitrary H.

This qualifies the Hom-parameter naturality layer. The geometric whole family,
whole comparison objects over J and their whole inverse laws are not thereby
constructed. The full index has nonidentity arrows, even though its Homs are
discrete path categories.

## Separate derived and declared boundaries

[Canonical lifts](canonical_lifts.lpfragment) first turn the old all-word
functor equalities into a path of code functions using the existing PiFunext.
Applying the existing path_lift operator produces complete functors on
J(n,p)=Path(CubeFaceCode(p,n)) and their whole comparison. This part adds no
assumption. PiHapply computes its code-function path back to the exact old
word proof, and the lifted point map computes to the old composite.

Those lifted presentations do not alone identify arbitrary primitive whole
actions or actual whiskered Hom functors. The [direct-reflexivity diagnostic](whiskering_before.lpfragment)
retains two rejected Cartesian PathLift-whiskering views for unrestricted A.
Its 3-input scope passes in 84.592s / 316,704 KiB, receipt
`20261112T224207Z-cb8da34fc1cb4443a17144a3051732a6`. These are failure-of-
reflexivity controls, not non-derivability or semantic-impossibility claims.

[Discrete-source reconstruction](discrete_eta.lpfragment) supplies one explicit
proof-side model/eta obligation:

```text
A is a set; F,G : Path(A) → C
(∀ a:A, F[a] = G[a]) → F = G.
```

It restricts the actual source category to Path(A), with A set-truncated.
Having a set of objects does not identify a general directed K with
Path(Obj K): the guard control rejects that application. C and the level
categories retain arbitrary higher cells. The contract reconstructs functor
objects; it does not identify arbitrary transformations between them. The
point data compared in the application are complete face functors, including
their higher action.

The semantic motivation is the inclusion of 0-categories into strict
ω-categories and its objects right adjoint in
[Ara–Guetta, arXiv:2503.08832v1, §2.15](https://arxiv.org/html/2503.08832v1#S2).
Inferring discrete-source reconstruction from that model is distinct from
transferring an LF proof: the current signature explicitly declares this eta
obligation. No unrestricted objectwise functor extensionality, category
univalence or new nerve-comparison contract is assumed.

The actual Hom comparisons then use the existing declared native whole-arrow
observation, the derived all-word equations and this one generic eta. The
native observation remains its original constructor agreement, not a newly
derived theorem. The
operational Hom maps contain only the existing action and pre/postcomposition
operators. No operational map receives an equality, reconstruction proof,
new strictness profile or independently supplied comparison cell.

## Qualification and replay

The **246-input coupled scope passes in 347.938s / 1,643,596 KiB**, receipt
`20261112T224821Z-f2671b4f0e694443a3e5a15bf83c4ce4`. Every preceding 241 input
is retained byte-for-byte, including the copied kernel. Both whole decoder
and encoder Hom comparisons, canonical-lift observations, the source guard
and unrelated-functor controls pass with the previous inverse/face consumers
and the native Ω normal form.

Warnings match the parent exactly in categories, rule families, term heads
and locations: 2,932 critical-pair reports and 181 replaceable patterns, with
no parser issue. This is not a confluence or semantic-consistency certificate.
There is no new rewrite/unification clause, operational runtime head,
production declaration or registered target. The new positive construction
commands stay below the 0.5s reporting threshold; imports dominate cumulative
time. The standalone reflexivity diagnostic imports only three files.

The coupled check retains 1200s/4GiB, `o=20,v=1024`, subject reduction,
serialization, the 64MiB file cap and no-swap containment. Host available
memory was 14,547 MiB before launch. The focused diagnostic uses the existing
explicit 450s/2GiB nucleus budget. Defaults and named profiles are unchanged.

The [manifest](../verification.json) source-pins both scopes and preserves all
prior modes unchanged:

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode index-hom-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode index-hom-integration
```

`path-lift-cart-whiskering-before` replays the two direct-reflexivity rejection
controls without importing the new eta.

Next internalize the geometric whole family and assemble the actual comparison
maps and inverse package over J, following the existing native nerve's owner
and observation architecture. Target/coefficient profile assembly, simplicial
coherence, required degeneracies, raw higher diagnostics and production/
frontend/final integration remain required. This Hom result does not close
NF-3C as a whole.
