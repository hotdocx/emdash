# Native nerve production-owner review

Date: 2026-11-17 UTC
Status: MVP/independent/owner interaction qualified; production compatibility and promotion open
Parent: [qualified MVP extraction](../mvp_extraction/README.md)
Plan: [MVP promotion](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md)

The review compares the eight existing-owner differences in the qualified
extraction with production at `2fac79b6`. Production source is still unchanged.
The current production kernel passes its warning-enabled baseline in 32.098s
at 90s/2GiB, receipt `20261116T231618Z-1bc0c41d2b6c4e9da87dd13a3a9595a8`.
This review is against the selected strict-functor, conventional-lax-transfor,
Cartesian-family and corrected-duality contracts; it is not a global model or
confluence certificate.

## Owner decisions

| Owner | Reviewed change and boundary |
| --- | --- |
| `emdash3_2.lp` | Complete existing projection ladders and normalized identity views; retain actual functors/arrows in proof-time comparisons. Duality/evaluation and Sigma/comma coherence keep their declared structural status. General FF and ordinary transformations remain lax; strict computation uses actual strict inputs or named constructors. No whole Sigma-section/displayed-functor identification is restored. |
| `emdash3_2_cubical_square_total.lp` | Move patterns from the newly defined `section_postcomp_sec` alias to its actual displayed-composition head. Preserve source, target, base change and identity-graph arguments. |
| `emdash3_2_diagram_evaluation.lp` | Total/alternating duality commutation, constant-functor computation and whole fixed evaluation coherence. Make the existing positive/negative cancellation assertions explicitly name their equality carrier and reflexive value. |
| `emdash3_2_gray_transformation_graph.lp` | Whole source/target graph beta and strict parameter reindexing, with the original graph transformation retained. No native reconstruction is inferred from object agreement. |
| `emdash3_2_join_cross_compatibility.lp` | Replace the former supplied cross-beta proof by its checked definition after the existing cross-data constructor receives its whole beta rule. |
| `emdash3_2_sigma_fibre_inclusion.lp` | Complete intrinsic Sigma-introduction action. The candidate below removes competing Hom-projection clauses and uses the core's existing canonical inclusion. |
| `emdash3_2_strict_functor_actions.lp` | Cat_cart instances of existing mapped-inverse application cancellation, retaining the actual F, endpoints and chosen inverse data. |
| `emdash3_2_walking_arrow_introduction.lp` | Canonical self-recursion/source generation for the actual walking endpoints and generator; a structural whole comparison, not arbitrary functor extensionality. |

The main-core review covers all 87 diff hunks. The principal groups are:

- strict-functor identity/composition after coefficient or duality tags erase;
- whole and capped fixed pre/postcomposition evaluation, preserving higher input;
- Cartesian transformation inclusion and primitive duality action;
- section postcomposition as existing displayed composition, with terminal/
  constant-family interpretations kept separate;
- Sigma introduction, projection and pullback action through actual Homd owners;
- whole intrinsic indices for weakening, identity graphs and forward Sigma
  uncurrying;
- normality on actual identities and extraction from the actual intrinsic
  modification, retaining nonidentity naturality cells; and
- represented profunctor/join projections at their canonical constructors.

The seven new core proof declarations identified as unreferenced in the earlier
static report are **retained**. They independently establish comparisons before
their computation/elaboration views are installed. Runtime reachability alone
was not a sufficient reason to delete that qualification evidence.

The two recorded precomposition congruence views are also retained during this
migration. Semantic redundancy does not establish identical behavior in the
current unifier; pruning them is a separate measured normalization question.

## Single Sigma-introduction owner

The qualified source had the same `fapp1_func(sigma_intro_tapp0_func …)`
projection in the core and the fibre-inclusion extension, with two presentations
of the same inclusion. The extension also repeated the capped projection.

The proposed extension defines `sigma_intro_transport_hom_func` using the
existing `sigma_intro_tapp0_func` in the negative Sigma-Hom family. It removes
both duplicate extension projections; the core remains their owner. The
separate existing `sigma_fibre_inclusion_func` API is preserved. This adds no
new primitive, equality argument or stronger transformation profile.

The owner-position check passes with subject reduction in **77.586s at
90s/2GiB**, receipt `20261116T234815Z-7f5e23a9bebd4ced9f72f03b25df4807`.
It includes the unchanged production section-postcomposition and Sigma-section
reviewers, agreement of ordinary/intrinsic identity-base Hom projections, and
preservation of an arbitrary base arrow and fibre input. Full MVP interaction
and production qualification are still required for this adjustment.

## Existing production consumers

The only active non-core rule patterns using `section_postcomp_sec` are in
`emdash3_2_cubical_square_total.lp`, covered by its candidate migration. Other
uses are definitions or assertions, including the represented-comma library
and the central diagnostic. Those consumers are not waived.

The unchanged 140-input central diagnostic, with the candidate owner overlay,
allocation-fails at 4GiB (521.527s) and 6GiB (506.342s). Both receipts confirm
the requested caps and identical formal inputs. The unfinished module stack
identifies `emdash3_2_represented_comma_families.lp`; no typing contradiction
has been established. A 24-definition trace with all original imports reaches
its 300-second limit during prerequisite loading, before those definitions.
The following controls separate prerequisite load from the failing consumer.

The reduced-import prefix passes all 24 unchanged definitions in 100.936s at
2GiB. A full command trace then completes 103 definitions and localizes the
allocation boundary to the existing identity-family target comparison and
`comma_basechange_gamma_target_link` (567.670s at 4GiB). The first family
definitions themselves are not the failure.

A candidate canonicalized `represented_comma_family_catd` through the existing
`homdc_op_edge_catd` owner. Its explicit whole agreement with the old pullback
body checked, but the nested `represented_comma_family_section` admission
failed; that broader alias change is unselected. The current smaller control
restores the original comma source and withholds only the two newly proposed
whole `sigma_map_func(identity)` rewrites. It changes no other input from the
original 140-input central attempt. It also allocation-fails (557.585s at
4GiB), so the two Sigma identity clauses have been restored. This control
does not justify changing their contract.

No saved successful central receipt matched the exact current production
inputs. The fresh unchanged-production baseline **passes in 566.930s /
2,535,008 KiB at 4GiB**, receipt
`20261117T021337Z-1ca5d0914dae4e93b292eda6e45cc721`.
The candidate's allocation is therefore an introduced integration regression,
not an existing baseline failure. A separate stable-section control restores
the former public `section_postcomp_sec` declaration and its original
identity/component/action rules while retaining other candidate changes.
Its core check reaches the 90-second limit without a typing error, then passes
unchanged at 180s/2GiB in **92.630s / 320,724 KiB**, receipt
`20261117T022819Z-284bac2b2fea415bbeb6b5ab4432f050`.
The same central consumer still allocation-fails at 900s/4GiB in 611.756s,
receipt `20261117T023228Z-23e9044ee2b849b284f6fe16341a2278`.
Restoring this head alone is therefore insufficient and remains unselected.
The type-formation diagnostic preserves the central import order and preceding
comma definitions, but checks the localized link's declared type without its
body. It passes with 97 inputs in **562.536s / 2,815,084 KiB** at 900s/4GiB,
receipt `20261117T025035Z-b68ac7ea0b3b49039e5fdb29a6deef50`.
Together with the preceding command trace, this localizes the allocation to
checking the original link body against its declared endpoints. It is
type-formation evidence only, never a proposed supplied link. The original
body is total duality applied to the existing two-step transformation; the
next review must retain that map and investigate its whole endpoint comparison.

The candidate is not promoted on the strength of a passing nerve-only scope.
The current production compatibility failure must be resolved or accurately
qualified before installing these global owner changes.

## Independent data reviewers prepared for promotion

The prepared PathOut-cone reviewer keeps the original whole-index construction,
its typed higher-action observation and its normalization query returning the
arbitrary input Ω. The square reviewer retains all six original typed filler/unit
controls from the native universal-transformation owner. Neither dependency
closure imports the native-arrow η interface.

Two stronger direct Ω-equality assertions were tried in addition to the old
reviewer, first as whole LF lambdas and then in a shared variable context.
Both fail during comparison of the inferred result carriers. They are retained
as failed extra observations, not evidence of successful reconstruction.
The selected reviewer keeps the original typed whole-action assertion and
exact normalization query; a replay must still verify the original Ω output.

The first combined replay checks the complete higher reviewer and prints the
original normal form `λ C c y z u v p q alpha beta A Omega, Omega`. It then
fails at the external square reviewer: five of its six assertions refer to
the owner's protected `nerve_postcomp_cell_view`. The extraction had moved
those observations outside their legal scope. All six original assertion
bodies and their order are now restored at the original owner, retaining the
helper's protection and the absence of native-arrow η. The external square
reviewer imports that checked owner. No mathematical body or computation rule
changes. The corrected 273-input combined replay **passes in 365.319s /
1,079,412 KiB at 900s/2GiB**, receipt
`20261117T030059Z-86992bfbb7b743b9a75e28652238b139`. It checks both independent
reviewers, all existing section/Sigma owner controls, and the whole public MVP.
The original Ω normal form is retained exactly. The stronger direct inferred-
carrier equality and full moving-cell reconstruction remain separate.

Registration and owning production gates remain open.
