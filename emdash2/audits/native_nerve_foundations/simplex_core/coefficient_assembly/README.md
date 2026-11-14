# Indexed coefficient maps for the augmented simplex nerves

Status: qualified non-library construction, 2026-11-13; comparison/inverse covariance remains open.
Parent: [whole coefficient action and face naturality](../coefficient_actions/README.md).

## Derived compatibility before internalization

For F:A→B, the independent coefficient squares are transferred to the actual
whole family actions. The resulting boundaries are complete functors on each
index Hom:

```text
post(N_p(F)) ∘ N_A,1(n,p) = pre(N_n(F)) ∘ N_B,1(n,p)
post(G_p(F)) ∘ G_A,1(n,p) = pre(G_n(F)) ∘ G_B,1(n,p).
```

The original face maps and all vertex counts, including zero, are retained.
The derivation uses the already proved coefficient square and existing
family observations. Reconstruction is used only for the face-code set
source; there is no component-extensionality principle for arbitrary lax
transformations.

## Construction interface

The two whole coefficient functors have type

```text
Cat_cart → Cart(Op(SemiDeltaPlus), Cat_cart).
```

Their object projections are the existing whole nerve families. Their first
Hom maps are actual functors on Cart(A,B), with a stable projection to the
indexed map induced by F. That map is classified as a strict transformation
on the index. Its components and pre/right index-Hom action project to the
original level action; the opposite Hom boundary is the derived comparison
above.

These coefficient functors and the whole parameter-Hom evaluation
observations are **declared construction interfaces**. They are not claimed
as a derived general introduction theorem. The defining whole evaluation
observation ties the complete parameter-Hom action to the already checked
level-map functor, including its higher parameter cells. Its independent
object readback is derived first through the actual evaluation/inclusion
functors; the whole observation is not inferred from that object readback.

The higher Homs of Cart(Index,Cat_cart) remain Cartesian. Evaluation uses the
actual inclusion into the ambient functor category rather than identifying
its modification categories. Arbitrary lax transformations between
coefficient functors are not admitted as Cartesian parameter arrows.

## Qualification

The 244-input qualification imports the complete parent first. It checks the
independent whole index boundaries, coefficient identity/composition,
component and whole parameter-Hom observations, and profile/noncollapse
controls. The explicit 1200s/2GiB cumulative profile preserves subject
reduction, warnings, serial execution, file limits and no-swap containment.
Receipt `20261113T235110Z-8316f65bcba2446cac51c1826fbafb65` passes in
577.641 seconds / 1,401,864 KiB. The unchanged parent import takes 576.09
seconds; the new constructor/consumer import takes 0.52 seconds. All 238
parent inputs and the retained higher-data normal form Ω are unchanged.
No production source or registered target changes.

The warning inventory is 2,954 critical-pair reports / 181 replaceable
patterns, with no parser issues. All inherited reports remain; 26 new
reports concern the two projection ladders and generic identity rules.
The [warning review](warning_review.json) records their typed comparison
boundary without claiming runtime confluence or adding suppression guards.

The [verification record](verification.json) pins the exact source fragments,
parent replay mode, checker and checked inputs. To reconstruct or rerun:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/coefficient_assembly/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/coefficient_assembly/replay.py
```

Covariance of the comparison/inverse package is separate and remains open,
as do cubical reuse, remaining raw-action qualification, required degeneracies
and production/frontend integration.
