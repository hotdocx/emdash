# Inverse coherence and the existing assembly boundary

Date: 2026-11-13
Status: owning repair and selected profiled inverse core qualified in the non-library scope; production promotion remains open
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

## Selected inverse-assembly boundary

The existing `emdash3_2_strict_pointwise_equivalences.lp` explicitly declares
whole inverse assembly and cancellation; despite the historical name, its
ordinary input type is unrestricted Transf. The [proposal](proposal.lpfragment)
restricts its use to the already classified strict decoder. It defines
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
Its higher inverse-coherence computation still needs qualification before
production promotion. The user selected this core boundary on 2026-11-13;
the independent strict encoder remains a reference, rather than the chosen
whole inverse. The original proposal file and receipt remain historical
evidence without edits to their checked bytes.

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

## Selected action interface

The [profiled core view](profiled_core.lpfragment) exposes left/right inverse
constructors and both whole laws only for an actual `StrictTransfor` forward
map. It is a defined view of the inherited assembly API, not a new universal
lax-forward inversion theorem. The [selected construction](selected.lpfragment)
uses that view for both inverse choices and their laws; the original
[proposal](proposal.lpfragment) remains byte-for-byte reproducible.

The [focused action consumer](profiled_action.lpfragment) checks both original
component choices and the existing internal-action projection. It also derives
a whole post/left path-image observation from the owning inverse theorem.
That theorem uses whole cancellation and represented-Hom reflection. The
observed cell is still the existing `tapp1_post_laxity_transf`; no second cell
is supplied and no rule turns its comparison into an identity. In particular,
`IsStrictCell` here is a proof-only path-image property, not an operational
strict-transformation wrapper or judgmental reflection.

The focused 9-input source passes in **155.414s / 346,188 KiB**, receipt
`20261113T073719Z-a0b44e5ac9d04950b61a51b44ea65fd2`, using the existing
450s/2GiB profile with subject reduction and warnings. The negative controls
reject an arbitrary lax forward argument and a reflexivity shortcut for the
post/left path-image agreement.

The [actual-index consumer](selected_consumer.lpfragment) additionally checks
the chosen maps of the whole `IsoEvidence`, the original encoder's complete
component Hom action, and its post/left whole Hom and face agreement.
The **259-input** coupled source passes in **509.854s / 1,639,600 KiB**,
receipt `20261113T074655Z-dacd039d4deb489f85664804b2b33e51`, at the existing
1200s/4GiB profile. All 255 shared inputs are unchanged from the proposal;
only its final program is replaced by the four selected view/consumer files.
The first import accounts for 508.93s of this run; the new consumer
declarations add less than a second after that import. This is cumulative
dependency cost, not a 510-second isolated inverse operation.
The warning inventory is identical in categories, rule families, term heads
and locations, with no parser issues; both native higher-data normal forms
are retained. This slice adds no rewrite or unification rule. The first
integrated attempt stopped at a wrongly explicit coefficient argument in the
new consumer; adding `@` at that call repaired it without changing the maps,
laws or rules. Its failed receipt remains in the execution inventory.

This qualifies the selected fixed-C whole indexed inverse package relative
to the generic core. It is distinct from expanding the inverse's intrinsic
comparison to a concrete mate formula, which the inherited API does not
specify. The chosen whole unit paths also have no claimed readback to the
original pointwise proofs. These limitations must survive production review.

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

The user explicitly chose the profiled inverse core on 2026-11-13. Its
strict-forward view, component/Hom action and proof-time extracted-cell
observation are now qualified together with the whole nerve inverse package. The
whole inverse laws remain declared generic structure; do not relabel them as
derived nerve universality. No general lax-forward use is admitted by this
selected view. Coefficient assembly, simplicial coherence, degeneracies and
final integration remain required; NF-3C and the goal stay open.

## Replay

The [manifest](verification.json) pins the current and earlier owner scopes.
The repaired source is assembled by adding the two comparisons to the exact
parent package; historical parent modes and production files are unchanged.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode owner-fixed --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode owner-fixed
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode selected-inverse-integration
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/replay.py --mode profiled-action
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/inverse_assembly_review/finite_profiles.py
```

`owner-production`, `owner-audit` and `owner-before-four` reproduce the
baseline distinction. The two omission modes preserve rejected hypotheses.
`unit-square-diagnostic` preserves the failed direct type-formation draft.
Those failed modes remain failures, not positive mathematical tests; rerun
them only when investigating their stated boundary.

`inverse-proposal` remains available to reproduce the pre-selection source.
