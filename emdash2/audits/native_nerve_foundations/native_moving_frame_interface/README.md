# Whole moving-frame transport

Date: 2026-11-16
Status: stable-owner and guarded left-boundary checks pass locally; original
higher-cell admission has two remaining constraints; full coupled qualification
and reconstruction remain open; not production promotion
Parent: [actual native index action](../native_negative_index_action/README.md)

## Construction and structural boundary

The original moving source is a point of a whole family. This audit constructs
its canonical presentation from existing operations, retaining the actual
native fibre categories and the original modification carrier.

Write O for `TotalOp_cat`, R for `CoAbove2_cat`, and T for `Op_cat`. The
transparent coefficient functor is

```text
N_K : Cart(K,Cat_cart) → Cat_cart
N_K(P) = O(Σ_(R K) O_fib(P)).
```

Its body is `total_op_cart ∘ R(Sigma_coeff) ∘ R(TotalOp_catd_func)`.
For I = Hom_C(y,y₁), D = Hom_C(x,y₁), H(b) = b∘u and R_v(a) = v∘a,
the entire alternative native Hom family is

```text
N_(T I) ∘ hom_con_int(H) ∘ R_v : Hom_C(x,x₁) → Cat_cart.
```

`family.lpfragment` checks its whole first Hom action at the **original**
native fibre categories and compares its projection with the separately
constructed whole transport. The 51-input scope passes in 195.034s /
932,732 KiB. The transport itself passes in 198.272s / 918,276 KiB.
These are semantic definitions, not new category constructors or proof casts.

The comparison with the original family action is a **declared structural
moving-frame law**, within the selected native-index interface. Its owner is
the surviving precomposition telescope and its two ordinary projections.
The complete evaluated negative frame remains a discriminator: evaluation,
Cartesian inclusion, both duality maps, Sigma Hom action and represented
precomposition are all retained. No arbitrary F or FF is made strict.

The earlier rules on family application did not provide the real consumer's
computation. Both the readable-alias and normalized-family attempts remain
unselected. The successful `precomp_action_candidate.lpfragment` works at
the actual precomposition owners instead.

Explicit generic Cartesian-duality coherence laws complete the whole
comparison and its component observations:

```text
O_map(O(A),O(B)) ∘ O(O_map(A,B)) ↝ id_Cart(A,B)
R(R(α)) ↝ α
T(R(α)) ↝ R(T(α)).
```

The first is one whole-functor rule; the latter two are transformation rules.
They are structural laws of the existing selected duality maps, not theorems
claimed from object beta alone. `Op_transf` and `CoAbove2_transf` already
require Cartesian transformations. Ambient lax transformations and their
noninvertible naturality cells keep their existing profile.

## Observations and remaining boundary

Current continuation: the repaired 590-input run passes the earlier point
comparison, then exposes an older whole-functor comparison that eager
`hom_precomp_along_func` expansion bypassed (407.913s). The working
`precomp_stable_candidate.lpfragment` keeps that fixed functor head stable and
compares it with the canonical Sigma map at proof time; its point projection
still computes. The unchanged old whole comparison and the newer source and
duality checks pass together in an 82-input scope (397.751s / 1,027,596 KiB).
No second legacy theorem statement or proof was weakened.

The whole fixed-input Hom/evaluation equation and its generic point equation
already check independently. The native point case needs the functor image
after it has reduced to b. An unrestricted comparison view interfered with a
core lax-transformation proof and is rejected. The retained view selects the
composite-functor case and explicitly checks both functors' image and the
fixed input. Its native positive case and changed-image/input controls pass
(11 inputs, 180.935s / 373,376 KiB).

The original native action declaration now has **two constraints instead of
five**. The three removed constraints were repeated occurrences of the same
left-boundary mismatch, not three independent theorems. The remaining equations
concern right whiskering under composition and the whole target higher action.
See `left_boundary_actual.json`.

A separate right-whiskering point equation is derived from the existing whole
first-Hom evaluation law. Its identity-factor comparison and noncollapse
controls pass (13 inputs, 90.420s), but adding this point view leaves both
original constraints byte-for-byte unchanged (`right_boundary_actual.json`).
It is therefore **unselected as a reconstruction repair**. Resume subsequent
work from `replay.py --mode stable-left --assemble-only`, without assuming
that this extra point view has solved its nested use. A full coupled run on
the stable-left snapshot is still required before promotion.

The actual source now computes to a pair with original base b and fibre
`R_v[A]∘α`. The printed value retains A and α. Both the original whole family
action and the canonical construction compare by typed reflexivity on the
qualified candidate. The source unit, changed-base and changed-filler controls
pass. The generic total-duality involution returns an arbitrary higher input
through both whole-first and component-first observation orders; the typed
changed-input control rejects collapse.

The combined 15-input local scope passes in 113.042s / 380,580 KiB with subject
reduction. It has eight additional critical-pair reports, all in the Cartesian
transformation-duality/projection families, and unchanged replaceable-pattern
counts. This is a bounded compatibility result, not a confluence certificate.

The 590-input coupled run retains all 582 parent inputs, changing only the
copied core and native owner among those inputs. It fails after 556.065s at
`native_fibre_precomp_context_before.lp`: an older reflexive proof compared
two precomposition presentations, but the new source now computes to `(a,h)`.
An independent runtime check confirms that exact value, retaining arbitrary
noninvertible h (221.617s). The old comparison statement is unchanged; its
proof now uses the symmetry of the already established canonical-value path.
The repaired owner passes in 206.362s. No operational value or constructor
was changed for this proof repair.

The larger context check reached its 450-second limit before the repaired
proof, during imports/native-owner checking. It remains a timeout, with no
attribution to host load or change to tool defaults. The full coupled run on
the repaired snapshot subsequently reached the next whole-comparison boundary. The prior failed aggregate is
not relabelled green, and the candidate remains unpromoted. A later continuation
must use the latest `stable-left` assembly, retaining this proof repair, before
resuming the coupled or original-reconstruction targets.

The earlier source-only stage's five equations are retained in
`precomp_boundary.json`. The current stable-left result reduces these to the
two equations above; it does not yet admit the original extracted cell.
The original Γ reconstruction has not been declared proved, and no operational
equality, `PathOver`, cast or supplied laxity field was introduced.

Next qualify those whole whiskering/target-action comparisons, then expose
U_t's higher beta through the existing `sigma_arrow_fibre` of the original
modification. Keep the actual input θ and its noninvertible higher cell. The
dimension-recursive nerve comparisons, required degeneracies and production/
frontend integration retain their existing qualification boundaries.

Concretely, with J = Hom_N(q,r), q = (x,y,u) and r = (x₁,y₁,v), the
remaining left boundary is the whole map `L(h) = tgt[h]∘u`. Compare its
existing Hom/evaluation presentation with `H_u ∘ tgt₁`, where
`H_u(b) = b∘u`, before projecting to individual h or higher δ. Then identify
the actual `tgt₁[δ]` with the inner Sigma base action on θ. This keeps the
next task on whole whiskering and target projection; it does not require
another source-family redesign or substitution of a raw three-cell carrier.

## Replay

`verification.json` pins every stage, emitted source and outcome. Default
replay checks the latest guarded left-boundary scope. The `stable-owner` mode
replays the 82-input old/new whole-owner comparison scope. The `family`
mode checks the independent construction on the unchanged parent.
Candidate modes install edits at their owning positions in a temporary full
source copy; they never edit the production owner. Failed modes preserve
specific unsuccessful comparisons, not positive acceptance gates.

The source-action comparison, the generic duality law and the full original
reconstruction are distinct claims. Carry a coupled receipt only at its exact
core/native-owner source snapshot. See the recorded coupled mode for whether
the present candidate has passed that integration scope.
