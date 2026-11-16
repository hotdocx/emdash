# Whole native target action

Date: 2026-11-16
Status: non-library candidate; whole target comparison and generic controls pass; original higher-cell reconstruction and coupled qualification remain open
Parent: [stable-left moving-frame candidate](../native_moving_frame_interface/README.md)
Plan: [native nerve adaptation](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Concrete consumer

Let N = LaxArrow(C), let h,t be the original squares in J = Hom_N(q,r),
and let A be their varying source-side cell. The actual modification fibre
Θ_A is `native_current_moving_fibre`, with its existing whole introduction
`native_current_moving_lift(A) : Θ_A → Hom_J(h,t)`.

The new definitions compare complete functors:

```
actual_A = (tgt₁)₁(h,t) ∘ native_current_moving_lift(A)
         : Θ_A → Hom_(Hom_C(y,y₁))(b,b₁)

projection_A = TotalOp_func((Sigma_proj1(P))₁(tail_β, source_A))
             : Θ_A → Hom_(Hom_C(y,y₁))(b,b₁).

actual_A ≐ projection_A.
```

P is the existing inner negative-index family; `source_A` is the actual
transported source, not a new tuple carrier. `whole.lpfragment` contains
both semantic definitions and the typed reflexivity consumer. The comparison
is derived relative to the generic candidate core laws below. It is a whole
comparison on each actual Θ_A, not yet an assembly over every outer parameter
or recovery of the original higher filler Γ.

## Declared generic computation

The candidate changes only a temporary copy of the core, at the recorded
owner positions. It adds:

1. Whole compatibility of total duality with Cartesian inclusion, and its
   constructor projection retaining already-Cartesian transformation data.
2. Whole compatibility of fixed postcomposition with that inclusion, with a
   stable Cartesian postwhiskering head and its component computation.
3. The `Cat_cart` object/whole-Hom/capped-Hom postcomposition projections.
4. Whole Sigma fibre beta and projection laws, including their actual
   total-dual observation contexts:

   ```
   Σ(FF) ∘ i_E(k) ↝ i_D(k) ∘ FF[k]
   π_E ∘ i_E(k)   ↝ const_k
   π₂ ∘ i_const(A)(k) ↝ id_A.
   ```

These are declared structural computation/coherence, not theorems derived
from the previous runtime rules. They do not give an arbitrary lax
transformation a Cartesian profile. The first Sigma law concerns a fixed
fibre and the normal identity base leg; it does not erase FF's comparison
on an arbitrary nonidentity base arrow. No operational symbol receives an
equality/path witness or a separately supplied laxity cell.

## Evidence and rejected intermediate states

The exact input inventories, checker identity, limits, receipts and source
edits are in `verification.json` and the edit manifests.

| Mode | Result | Interpretation |
| --- | --- | --- |
| `before` | Fails, 240.678s | Both whole maps form; their comparison does not. |
| `inclusion-sr` | Fails, 3.819s | The postwhiskering component rule needs the Cartesian postcomposition projection ladder. |
| `cart-action` | Fails, 245.421s | The profiles survive, but the Sigma fibre composite still does not compute. |
| `fibre-beta` | Fails, 180.785s | An existing base-projection proof also needs the corresponding whole projection/introduction beta. |
| `whole` | Passes, 246.603s / 900,656 KiB | Complete native target functors agree on the original modification fibre. |
| `controls` | Passes, 133.615s / 366,040 KiB | Generic whole/projection consumers pass; ambient lax cells and nonidentity-base FF comparisons remain noncollapsed. |
| `original-action` | Fails, 261.424s / 943,564 KiB | The original higher-cell admission retains two boundary comparisons. The whole target result is not yet exposed in this nested consumer. |

All runs use the pinned checker with subject reduction, warnings,
`OCAMLRUNPARAM=o=20,v=1024`, 450s / 2GiB, the serial resource guard,
64MiB file limits and no swap. No production source is changed.

Warnings are **not unchanged**: the final whole scope adds twelve critical
pair reports and two replaceable-pattern reports relative to `before`.
They concern the new Cartesian inclusion/duality/whiskering projections.
`warning_inventory.json` records counts, inventory hashes and changed heads
and families; complete locations remain in the pinned, reproducible logs.
No parser issue is reported. The passing consumers qualify their stated
observations; full overlap and coupled qualification remain required before
promotion. Do not infer confluence or completed reconstruction from this pass.

## Replay and continuation

```
python3 emdash2/audits/native_nerve_foundations/native_target_action/replay.py --mode whole
python3 emdash2/audits/native_nerve_foundations/native_target_action/replay.py --mode controls
```

Use `--assemble-only` to verify exact source assembly without running the
checker. Failed modes intentionally retain a failing checker result.

The unchanged original `native_index_action_reference.lp` has now been
retried; `original_boundary.json` records its two remaining constraints.
Next expose the whole comparison through its actual projections. Preserve the
remaining source-whiskering boundary and Γ; do not replace the moving fibre
by raw pair data. The larger coupled gate, original reconstruction,
degeneracies and production/frontend integration remain open. This tranche
advances the shared native-arrow gate; it adds no new face or degeneracy
operation and does not assume a nerve-specific inverse law.
