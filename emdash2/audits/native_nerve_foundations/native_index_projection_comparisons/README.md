# Native-index projection comparisons

Date: 2026-11-16
Status: independent projection proofs checked; runtime completion is an
unselected owner-position candidate, not production promotion
Parent: [actual native-index action](../native_negative_index_action/README.md)

## Decision and scope

The next structural task is to complete the higher-action projection contract
of the existing native negative index and its Sigma/Hom boundaries. This is
within the already selected whole native-index interface. It does not assume
the dimension-recursive nerve equivalence, introduce an operational equality
argument, or replace the original modification with an easier carrier.

For a canonical native modification whose data are `(A,(B,Γ))`, the intended
higher observation must recover the actual fibre cell Γ, with source and
target computed from the same whole owners. The general observation must
retain the original modification before it becomes constructor-visible.
Whole action, its capped projections, identity/composition interactions and
the retained noninvertible cell are parts of this contract. A standalone
rule returning Γ without those boundary computations is not accepted: the
parent audit already records its subject-reduction failure.

The present experiment isolates the existing `Sigma_proj1_func` ladder.
Its first whole Hom already has a proof-time total-dual Sigma interpretation.
We derive its arbitrary-arrow point and identity consequences independently,
then test a runtime projection completion against that existing meaning.
The first whole Hom head remains stable; its next whole Hom action is refined.

## Checked evidence

- `sigma_projection_proofs.lpfragment` derives the whole interpretation,
  arbitrary-arrow point comparison and identity projection. The unchanged
  selected core passes in 87.200s / 312,960 KiB. No new core rule is needed
  for these proofs.
- `base.lpfragment` proves the base projection of the original moving-source
  equality by applying the existing Sigma projection to the whole source-pair
  path. The subsequent typed reflexivity observation still fails. A proof of
  the equation is not automatically a conversion rule for its projections.
- `sigma_point_candidate.lpfragment` caps the existing first-Hom meaning on
  arbitrary arrows with visible outer objects, retaining the whole Hom owner.
  Its identity observation does not expand the identity arrow itself.
- `sigma_next_candidate.lpfragment` generalizes the existing next-Hom rule
  to arbitrary endpoint arrows. The first, unit and next whole observations
  pass, but the capped next observation requires its companion rule.
- `sigma_capped_candidate.lpfragment` supplies that companion at the same
  owner, together with the constructor and constant-family observation joins.
  All five observations pass in 78.276s. The additional higher-unit,
  constant-family, stable-constructor and typed noncollapse controls pass in
  92.954s. Subject reduction remains enabled throughout.

The candidate produces 16 additional critical-pair reports in the focused
scope: 15 in the `fapp1_fapp0`/`fapp1_fapp0` family and one involving
constant-family Sigma reduction. Two replaceable-pattern warnings arise
from the narrow identity clause. This is not a confluence qualification.
The checked observation joins support the candidate; they do not replace
the broader coupled interaction gate required before selecting it.

## Qualification boundary

The first real native consumer, `native_index_action_reference.lp`, still
fails in 153.672s / 943,576 KiB with **exactly the same five constraint
expressions** as the parent audit. These are three distinct boundaries:
source fibre, source base (repeated), and target higher action. Thus the
generic Sigma projection completion is not the solution to that consumer
and is not selected. Its passing local observations are evidence about the
generic projection interface only.

Continue at the earlier semantic owners:

1. Expose the whole moving-frame transport with the already-proved object
   formula `q_A ≐ (b,(v ⋅ A) ∘ α)`, so both of its Sigma projections see the
   same boundary. Prefer that whole owner to commuting arbitrary
   `sigma_Fst`/`sigma_Snd` through an expanded composition.
2. Specify the whole target higher-action compatibility with the actual
   inner Sigma base projection on the original modification θ.
3. Complete U_t's canonical higher beta by returning the existing
   `sigma_arrow_fibre θ` at those aligned boundaries. For a visible inner
   constructor `(B,Γ)`, its existing beta returns Γ. Keep the general θ and
   whole/next-Hom action; do not replace them by raw triple declarations.

These belong to the selected structural native-index/comma interface. A
declared compatibility must be labelled structural, not reported as a derived
theorem. The moving-frame formula is already proved independently; the
whole computational realization and the remaining target compatibility are
still obligations. No standalone assertion of the nerve inverse substitutes
for them. This is a feasible next candidate, not a completed qualification.

The selected core and native owner remain unchanged. The prior 582-input
coupled receipt applies to that unchanged selected state, not to this runtime
candidate. Original varying-cell reconstruction, the full native U_t higher
action, required degeneracies and production/frontend integration remain open.

`verification.json` records exact sources, checker, outcomes and resource
profiles. `replay.py` assembles the pinned parent, applies only the requested
candidate stage in a temporary full source copy, and checks the selected
consumer. Default replay checks the independent proofs on the unchanged core.
Failed modes preserve the diagnostic boundary; they are not positive gates.
