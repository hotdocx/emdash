# Face-address order experiment — not adopted

Date: 2026-10-27
Status: typing/local-projection check passes; outer-pair order does not match the selected decoder; unselected historical experiment
Owner: [native implementation outline](../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: `faces-order-pending` in [the replay record](../reverse_verification.json)

Review update, 2026-11-07: the [whole outer-face comparison](../cube_structural_eta/faces/README.md)
identifies native outer source/target with fixing the right tensor coordinate.
The retained first coordinate runs from vertex 00 to 10 at the source endpoint;
the left-first experiment instead gives 00 to 01. Both whole map comparisons
and concrete coordinate observations were checked. This is a convention
mismatch with the actual decoder, not a request for a tensor permutation.
The full all-dimensional address interpretation remains separate work.

The retained fragment is the exact checked experiment. It builds immediate
geometric face maps in left-tensor-factor-first order using existing native
address syntax, coevaluation axes and fixed second-factor tensor maps.
Its tests establish its chosen local order. **Its comment claiming repository
coordinate order is contradicted for the outer pair by the later decoder
comparison.** Do not treat that comment as an active contract.

The chosen positive cube decoder uses left curry, placing a first tensor
coordinate inside the remaining diagram. The whole square comparison now fixes the outer pair; inherited-coordinate
compatibility and arbitrary-dimensional address numbering remain open.
No tensor permutation or new index morphism has been adopted.

The type check is retained as evidence of map formation only. Do not promote
this candidate as the native address interpretation. Both core nerve inverse
constructions have since been qualified; current work has returned to the
whole face/index comparison. `--mode faces-order-pending --assemble-only` reconstructs the
exact source, including its historical unqualified wording.
