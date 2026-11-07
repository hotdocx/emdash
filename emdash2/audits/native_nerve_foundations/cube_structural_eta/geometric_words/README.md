# Independent geometric maps for cubical face words

Date: 2026-11-07
Status: qualified non-library geometric maps; later continuation qualifies functoriality; whole comparison remains open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [native/walking word comparison](../words/README.md)

The geometric maps are constructed from the existing fixed-bracketing shapes,
right tensor action, coevaluation and uncurry. Their operational bodies use
neither the native cell levels nor the native encoder/decoder. The combined
check still imports the earlier comparison consumers as integration evidence.

Current continuation: [all-code geometric composition](../geometric_composition/README.md)
now closes the coface-composition and reversal/substitution obligations recorded
below. The earlier replay retains its original scope; whole geometric/native
compatibility and common-index packaging remain open.

## Shape construction

Write Q₀=1, Q₁=I and Qₙ₊₂=I⊗ᴿQₙ₊₁. The [operator module](operators.lpfragment)
retains the existing definitions of fixed profile precomposition, right tensor
mapping and its fixed-closure readback, and the all-degree first-coordinate
endpoint family. It excludes
their optional profile-restoration and target-naturality proofs. Source pins
for those reused definitions are in the shared manifest.

A total keep-map operation takes F:Qₚ→Qₙ to Qₚ₊₁→Qₙ₊₁:

- If both dimensions are positive, use I⊗ᴿF.
- If p=0<n, use the whole coevaluation axis at F[*].
- If n=0<p, retain the first coordinate using right uncurry of the constant
  B-diagram family; this is the explicit projection I⊗ᴿB→I.
- At p=n=0, use id_I.

The last-but-one branch is not reached by positive-source cofaces, but makes
the operator total without impossible-index proof arguments. The terminal
source/target cases use actual maps, not an identification I⊗ᴿ1=I.

The physical left-first word interpreter uses the existing indexed induction:

```text
H[∅]   = id_1
H[L f] = first_face₀ ∘ H[f]
H[R f] = first_face₁ ∘ H[f]
H[* f] = keep_map(H[f]).
```

## Coordinate convention

The native word's first coordinate is the rightmost tensor coordinate.
[Indexed reversal](reverse.lpfragment) therefore reverses each word while
preserving its source/target dimensions and its endpoint labels. The actual
shape map is H[reverse(f)]. No tensor permutation or associativity map is used.

The [reversal proof](reverse_laws.lpfragment) uses the same generated indexed
induction to prove append/reverse compatibility and involution. This does not
yet assert compatibility with raw-code substitution.

The [map module](maps.lpfragment) provides whole shape maps Qₚ→Qₙ and geometric
restriction functors G(Qₙ,C)→G(Qₚ,C), as well as whole code-Hom functors with
those actual object values. The native outer square code gives the axis
00→10; the inherited source code gives 00→01. Zero and selected endpoints
retain their original computations.

## Actual consumers and remaining boundary

The [consumer module](controls.lpfragment) relates both native public outer
square codes to their actual geometric restrictions in both comparison
directions. It uses the already proved all-word native/walking comparison and
whole closure evaluation. It also checks a general directed diagram cell's
component after restriction along an arbitrary face word.

This tranche adds definitions and proofs only. The later continuation above
qualifies geometric identity/composition. All-dimensional comparison with the
native/walking action and whole common-index nerve packaging remain open.
Fixed-parameter closure beta/
eta is not silently treated as complete parameter naturality. The earlier
right-target naturality and mixed-coherence contracts are not imported here;
any later use must be identified explicitly. Remaining degeneracies and
production/frontend integration stay in the goal.

## Qualification and replay

The final **195-input coupled scope passes in 517.361s / 1,595,852 KiB**,
receipt `20261107T075220Z-3e0514cd5c7243f1804a1ad644218a2c`.
The earlier all-map scope passed separately in 436.406s. Both use subject
reduction, warnings, serial execution, 64MiB file limits, no swap and the
existing explicit 1200s/4GiB profile with `o=20,v=1024`.

Warning categories, rule families and term heads match the preceding word
scope exactly: 2,936 critical-pair reports, 181 replaceable patterns and no
parser issues. No new proof/consumer command above 0.5s was reported apart
from imports. This is not a confluence or whole-runtime performance claim.
The retained operator blocks match their original source bytes; only their
necessary definition/readback slice is imported here.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-words-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-words-integration
```

The [shared manifest](../verification.json) pins the exact sources, imported
contracts and receipts. All previous replay modes and production sources
remain unchanged. The next decisive work is all-word comparison and
parameter-compatible closure comparison, then whole index packaging.
