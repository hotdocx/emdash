# Independent review of the November 12 nerve continuation

Date: 2026-11-13 UTC (November 12 local review)
Status: qualified review correction; historical checks and open boundaries retained
Scope: `d7c32796..5bf90566`, including `298e815d`, `34049221`, `5bf90566`
Owner: [native adaptation plan](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Decision and provenance

Retain the recursive constructions and four generic whiskering projection
clauses. Reformulate the discrete-source assumption at the existing PathLift
reconstruction, deriving the former extensionality helper. Tighten the
qualification of raw directed-laxity computation and whole-index assembly.
No production source, checker patch, tool, TypeScript file or standing SOP was
changed in the reviewed interval. There is no reason to reset the branch or
discard the prior recursive proofs.

The [review record](review.json) inventories all 39 changed files with hashes,
the three commits, transcript provenance, decisions and execution receipts.
All old manifest artifacts and all prior replay modes retain their original
pins. The worktree was clean at the review start; the interrupted work after
`5bf90566` only read sources. In particular, it had not implemented the whole
geometric family or comparison objects.

Transcript review places the two source/target postcomposition agreements
before the interruption, on November 7. Their first coupled check is receipt
`20261107T125915Z-1de542e06dd54e23ab760f00d1cdfcf3`. The November 12 resumption
added the evaluation agreement and discrete-source extensionality. This
distinction matters for attribution, but the review assesses all three
commits on their mathematical and computational content.

## Disposition of the implementation

| Change | Independent assessment |
| --- | --- |
| Fixed prewhiskering component and capped modification clauses | Keep. Evaluation at i after prewhiskering by D is evaluation at D[i]. The actual D and higher input remain present. |
| Fixed postwhiskering component and capped modification clauses | Keep. Evaluation after postwhiskering by H applies H's Hom action to the original component. H is not erased. |
| Whole source/target coherence for lax postcomposition P | Keep as explicit canonical-constructor agreements. Fixed-object β alone does not derive these whole parameter equations. |
| Whole evaluation coherence for P | Keep as an explicit additional agreement of canonical composition with evaluation. Component/modification tests support it but are not a complete raw-laxity verification. |
| Coefficient naturality, first-axis and peeling laws | Keep the actual maps and staged proofs. Nat induction quantifies over the coefficient, so its successor can instantiate the induction hypothesis at the required mapping category. |
| All-word decoder/encoder comparisons | Keep. Indexed induction includes zero and impossible cases, retains coordinate reversal, and uses independent geometric face maps. Encoder compatibility uses the actual inverse-square construction. |
| Canonical index-Hom lifts | Keep. Existing PiFunext and path_lift derive these lifts from complete face-functor equalities without a new premise. |
| Actual index-Hom comparisons | Keep conditionally on discrete reconstruction and the pre-existing native arrow-observation contract. They are not yet whole comparison objects over the directed index. |

The four clauses use existing rigid composition/whiskering and component
owners. Their exceptional capped companions address measured competing
projection orders; they are not immediate unfoldings of invented primitive
heads. Their existing controls cover both orders, identities, composition and
unrelated modifications. They impose no strict naturality on an arbitrary
transformation. The reviewed source adds no nerve-specific reduction or
unification rule. Warning equality is useful interaction evidence, not a
confluence proof.

The semantic reference for closed composition and discrete-source
reconstruction is [Ara–Guetta, §§1.5–6, 2.15 and 2.21](https://arxiv.org/html/2503.08832v1#S2).
Its biclosed structure motivates coherent enriched composition; its inclusion
of sets as zero-categories motivates reconstructing a strict functor from a
discrete source from its object function. This is semantic justification for
the selected interfaces, not a transferred LF proof or certification of these
implementation rules.

## Corrected discrete reconstruction contract

The [selected replacement](discrete_reconstruction.lpfragment) defines

```text
reconstruct(F) = path_lift(object_function(F)).
```

Its object β and its agreement on already lifted object functions follow
from the existing PathLift computation and PiFunext. The one explicit model
obligation is now

```text
A is a set, F : Path(A) → C  ⟹  reconstruct(F) = F.
```

The former `native_path_set_functor_ext` is a definition obtained by applying
PathLift to the object-function equality and composing with these η paths.
A reverse-implication lemma derives this η from the old extensionality
scheme. Thus this is an owner-explicit reformulation of the same assumption,
not an extra assumption or a claim to have eliminated it.

The reconstruction is a function on functor objects used in proofs. No new
functor on a lax mapping category is claimed. No operational nerve map takes
η, a set proof, an equality proof or a supplied comparison cell as an argument.
The existing negative control still rejects use on arbitrary directed K,
even if Obj(K) is a set. In particular, the whole semicube index cannot be
reconstructed from its vertices by this contract. Its individual Homs have
the required Path(CubeFaceCode) form.

Historical `index-homs` modes retain their old source and assumptions. The
reviewed continuation overrides only the emitted discrete reconstruction
module, leaving the actual Hom comparison proofs unchanged.

## Validation and unresolved diagnostic

The fresh committed-baseline replay passes: 246 inputs, 290.751 seconds,
1,616,376 KiB, receipt `20261113T002442Z-7704e853d5964d3dbbab6cfab0eab5b9`.
The corrected coupled scope also passes: 246 inputs, 910.794 seconds,
1,633,216 KiB, receipt `20261113T012440Z-6f23d3eae60d4ebb972499ac742ad936`. The only changed input is the
reconstruction module; both actual Hom proofs and all other 245 files remain
byte-identical. The native Ω and retained modification normal forms pass.
Warning categories, rule families, term heads and locations match exactly:
2,932 critical-pair reports, 181 replaceable patterns, no parser issue.
The slower run is already slower in unchanged imports before reaching the
changed module; new reconstruction/proof commands remain below 0.5 seconds.
No host-load cause or code regression is inferred from this timing difference.
Both use the existing explicit 1200s/4GiB scope, SR on, warnings on,
`o=20,v=1024`, serialization, 64MiB files and no swap. Defaults and named
profiles are unchanged.

A new [raw comparison diagnostic](raw_laxity_boundary.lpfragment) inspects
the intrinsic post/left laxity cell of evaluation after P against the cell
of the original transformation at the evaluated arrow. It imports none of
the three P-coherence agreements. The direct assertion fails while aligning
its two boundary types, before comparing the cells (223.072 seconds, receipt
`20261113T003736Z-2cff930bf711412bbb93d2649463aa5d`). The reviewed reconstruction
module had checked earlier in that scope; this does not replace its coupled
positive gate.

An [unrestricted normalization trace](raw_laxity_trace.lpfragment) then
reached 450 seconds without producing a normal form, receipt
`20261113T011433Z-978209beb4c640df98e978ad0e1dc669`. The planned before-variant
was not run after that timeout. Neither result establishes a collapsed
noninvertible cell, a mathematical counterexample, or a before/after
regression. It also does not qualify the requested computation. Do not
repeat this unchanged trace or add an identity/reframing axiom to make it
green. Revisit the boundary at its intrinsic owner if required by the next
concrete consumer or by production promotion.

Replay the selected correction with:

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode reviewed-index-hom-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode reviewed-index-hom-integration
```

`review-raw-laxity-boundary` and `review-raw-laxity-trace` preserve the failed
and timed-out diagnostics. They are not positive gates.

## Continuation boundary at the review checkpoint

The subsequent [whole-family continuation](../whole_family/README.md) qualifies
the geometric internalization stage recommended below; comparison objects
and their inverse package are still required.

Next internalize the geometric family by the same explicit owner and
observation architecture as the existing native nerve. Its object projection
must retain the independent geometric level; its arrow observation must retain
the independent face map. Derive its complete Hom observation using the
reviewed reconstruction, and compare the actual actions of both whole
families. Any declared internalization/observation must be labelled as such.

Then assemble the actual comparison objects and their inverse package. A
typed opaque StrictTransfor or an asserted equivalence is not a substitute
for this construction: retain the original decoder/encoder, full action
observations, profiles and independently qualified inverse computation.
Simplicial coherence, required degeneracies, raw higher computation and
production/frontend/final integration remain open. The present review does
not close NF-3C or the persistent goal.
