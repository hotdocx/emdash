# Inverse coherence and the existing assembly boundary

Date: 2026-11-13
Status: owning repair and conditional inverse proposal checked; inverse proof-boundary choice pending
Parent: [comparison constructors](../comparison_roots/README.md)
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## What is being compared

The current decoder D and independently declared encoder E have the original
levelwise maps and checked Hom-action comparisons. Their whole inverse
equations remain open. Pointwise unit paths are not automatically coherent
as a modification over the index.

The [finite semantic model](finite_profiles.py) makes two separate boundaries
explicit. It checks the strict 2-category axioms for B²(M), with one object,
one 1-cell and a commutative monoid M of 2-cells, and uses the walking arrow
as index. A modification from comparison a to comparison b with components
(m₀,m₁) satisfies b+m₀=m₁+a.

- For Boolean join, a lax comparison 1 has identity component 1-cells but no
  whole inverse: every candidate composite still has comparison 1, while
  the only invertible modification components are 0. Thus unrestricted lax
  pointwise-inverse assembly is not valid under these ordinary semantics.
- For Z/2, the chosen unit components (0,1) do not fit an independently strict
  inverse with comparison 0. They fit an inverse with invertible comparison
  1 and exactly the same component 1-cells. The strict inverse also admits
  different coherent units (0,0). This does not show that the particular
  nerve encoder has no coherent units, or refute a correctly profiled inverse
  criterion.

The model is independent evidence about profiles and unit choices, not an
omega inverse theorem or validation of Lambdapi's extracted inverse laxity.
The distinction between strict and lax naturality is also consistent with
[Ara–Guetta, arXiv:2503.08832v1, §2](https://arxiv.org/html/2503.08832v1#S2).
That reference is not being claimed to supply the native inverse-assembly
theorem used by the following proposal.

## Unselected implementation proposal

The existing `emdash3_2_strict_pointwise_equivalences.lp` explicitly declares
whole inverse assembly and cancellation; despite the historical name, its
ordinary input type is unrestricted Transf. The [proposal](proposal.lpfragment)
restricts its use to the already classified strict decoder. It would define
an ordinary whole encoder through that inverse construction, preserving each
original levelwise encoder as an actual component.

Both inverse choices and whole laws come from that existing core contract.
The comparison of its whole left/right inverses uses categorical uniqueness,
not component extensionality; one chosen inverse then gives an IsoEvidence
package. This is conditional on the generic assembly contract. It is not a
derivation of that contract from the selected nerve universality interfaces.

This proposed encoder is not identified with the independent strict encoder
merely because their components agree. The existing API does not specify
readbacks of its whole unit paths to the supplied pointwise unit proofs.
Its higher inverse-coherence computation also needs qualification before
adoption. No proposal has yet replaced the active comparison constructors.

The checked proposal has the following exact boundary:

```text
D(C)        = the retained strict decoder, viewed as an ordinary transfor
u(C)[n]     = the original two component inverses and their existing laws
L(C), R(C)  = the generic left/right inverse constructions applied to D,u

L ∘ D = id_G,  D ∘ R = id_N      existing generic core contracts
L = R                           derived by categorical inverse uniqueness
D ∘ L = id_N                    derived using that equality
```

Both L[n] and R[n] compute to the original encoder at arbitrary internal n.
The whole pre/right Hom action of L agrees with the retained encoded face
action. This gives a concrete alternative to supplying another nerve-specific
inverse law, but changes the proof boundary: generic inverse assembly becomes
core structure for this result, and the whole encoder is defined by it.

## Owner regression exposed by the proposal

The full source import stops in `represented_precomp_laxity_path`, before the
proposal itself is checked. The [execution inventory](review.json) records
the exact scopes. The unchanged production owner passes with its production
kernel in 101.369s. It fails with both the current audit kernel and the audit
kernel without the four November 12 whiskering clauses. The issue therefore
predates those four clauses. Removing the identity-input fold or the newer
precomposition congruence rule individually does not repair it.

A scoped unification trace locates the failure in the source of intrinsic
composition. Two-sided Hom action has exposed the form

```text
pre(FF)(target(FF) ∘ (homd(GG) ∘ GG))
```

against `homd(GG∘FF) ∘ (GG∘FF)`. The two-arrow raw precomposition comparison
prematurely identifies different intermediate families, demanding P=Q in
the represented consumer. The [normalized Homd view](normalized_homd.lpfragment)
retains the operands of the existing whole Homd composition law. With the
identity presentation checked as a side condition, that false constraint is
removed. A remaining mismatch compares an included Cartesian composite with
the same included maps composed in Catd.

The [Catd composition comparison](catd_comp.lpfragment) supplies the displayed
spelling of the existing Functor_cart inclusion law. It matches only two
actual strict-transformation constructors; general lax displayed maps are
not promoted. A runtime-fold trial was rejected because it hid the composition
form consumed by the first comparison; an earlier owning position also failed
SR before the Transf/Functord classifier comparison was available. Both
selected joins are proof-time comparisons, and runtime owners remain intact.
The [controls](composition_controls.lpfragment) retain the two original maps
and target action and reject their replacement. This repair adds no inverse
law or nerve-specific equation.

The repaired full inverse owner and controls pass in 145.647s, receipt
`20261113T063037Z-6770f602cd3e4466a6345bb287edf6f3`. The full **256-input**
nerve/owner/proposal scope passes in **443.557s / 1,667,536 KiB**, receipt
`20261113T064056Z-fe1e0263b3054d8d9df5ce551173203e`. The proposal includes both
whole inverse laws, actual component readbacks, complete Hom-action agreement,
and rejection of arbitrary lax forward inputs or identification with the old
independent encoder. These are conditional results relative to the explicitly
identified generic core contract, not a proof of that contract.

The coupled scope changes only the copied kernel among the 253 parent inputs.
Warning categories, families, heads and mapped locations remain identical:
2,936 critical-pair reports and 181 replaceable patterns, with no parser issue.
The native Ω and modification normal forms remain. The existing raw-unit
boundary and its four identity-overlap reports are not claimed repaired.
The focused owner uses 450s/2GiB and the coupled scope 1200s/4GiB, with SR,
warnings, `o=20,v=1024`, serialization, 64MiB files and no swap. Host headroom
before the coupled run was 15,203 MiB. Defaults and named profiles are unchanged.

The earlier [direct unit-square draft](unit_coherence_initial.lpfragment)
failed during type formation, before its proposed coherence controls. It is
retained as an unselected diagnostic, not a mathematical counterexample or
a completed direct-coherence construction.

## Next qualification

Choose the inverse proof boundary explicitly before replacing the active
encoder: either use the correctly profiled generic inverse core and qualify
its required computation, or retain the independent encoder and continue
constructing unit coherence from the nerve universality interfaces. The
normalization repair is independent of that choice. Coefficient assembly,
simplicial coherence, degeneracies and final integration remain required;
the current goal and NF-3C stay open.

The user has been asked to select the inverse proof boundary. That choice is
pending; the active encoder and the current uninhabited inverse obligations
have not been replaced by the conditional proposal.

## Replay

The [manifest](verification.json) pins the current and earlier owner scopes.
The repaired source is assembled by adding the two comparisons to the exact
parent package; historical parent modes and production files are unchanged.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode owner-fixed --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode owner-fixed
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode inverse-proposal
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/finite_profiles.py
```

`owner-production`, `owner-audit` and `owner-before-four` reproduce the
baseline distinction. The two omission modes preserve rejected hypotheses.
`unit-square-diagnostic` preserves the failed direct type-formation draft.
Those failed modes remain failures, not positive mathematical tests; rerun
them only when investigating their stated boundary.
