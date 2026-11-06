# Whole section-weakening index and a canonical PathOut cone

Date: 2026-11-06
Status: qualified non-library continuation; cone graph and original native inverse remain open
Parent: [recursive Sigma-introduction index](../sigma_intro_index/README.md)
Owner: [computational reassessment](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md)
Evidence: [source pins and receipts](verification.json)

## Whole construction

For R,E:Catd(K) and an actual lax section s:Π_K E, the existing constructor
section_weaken_funcd(R,E,s) has constant fibre functors with value s[k].
The [new index projection](weakening_index_owner.lpfragment) supplies its
complete index action. For I=Hom_K(x,y), write

```text
S = TotalOp_catd(homd_(id_R,x,u,y,v))
T = TotalOp_catd(homd_(id_E,x,s[x],y,s[y]))       : Catd(O(I)).

U = piapp1_func(s,x,y) ∘ terminal_S             : Functord(S,T).
```

Homd_index_from_total_family_func(I) takes this actual whole U back to the
existing intrinsic-index type. The terminal input is the known Cartesian
terminal constructor; s remains generally lax. No comparison cell, equality
proof or inverse is an operational input. No new primitive index classifier
is introduced. This refines the existing weakening constructor's whole
computation; it is not inferred merely from its previous scalar beta.

The [constant-source introduction](hom_section_cone.lpfragment) consumes a
whole represented-Hom section:

```text
s : Π_K Hom_C(c,F[−])
cone(s) : Const_K(c) ⇒ F.
```

Here “constant source” refers to Const_K(c); the represented family and its
section generally vary along K.

It is a new structural introduction constructor, with component piapp0(s,k)
and whole fixed-source internal action given by section weakening. Its direct
tapp1_func and tapp1_fapp0 projections give the same pre/right action: constant
in the base arrow because the source functor is constant. The original
section owns the directed post/left comparison and all its higher data.
No arbitrary transformation is made strict. A category-level equivalence
between all section and transformation classifiers, or whole functoriality
of this constructor in every external parameter, is not claimed here.

Its canonical [PathOut instance](hom_section_cone.lpfragment) uses the actual
second-projection section sigma_functord_sec(id_Rep):

```text
cone_c : Const_(PathOut_C(c))(c) ⇒ Sigma_proj1.
```

For an arrow (p,α), its directed comparison reads the original α. The
[whole index reference](cone_index_reference.lpfragment) is admitted at the
actual intrinsic target, with the index variables internalized. The
[whole comparison](cone_index_comparison.lpfragment) between the extracted
index and that reference passes. These are whole maps over O(Hom_PathOut),
not separate functions at selected arrows.

## Actual computation and repairs

Three measured normalization issues appeared along this construction:

1. The Sigma section's scalar intrinsic action still required a literal
   target-family tag. [Inferring that tag](sigma_section_cell_target_edit.json)
   preserves the Sigma-base and terminal-source guards and agrees with the
   parent's already-qualified object projection policy.
2. A small bound-parameter query stopped at fapp0(Const_func(α))(…). Its
   duplicated inferred category tags had different proof-time-equal
   presentations. [Inferring the tags from the constructor](constant_beta_tag_edit.json)
   restores beta. Changed-value and wrong-source/wrong-target controls pass.
3. The chosen Terminal_func had no object/Hom projection ladder. The
   [three constructor projections](terminal_action_owner.lpfragment) now
   return Terminal_obj, Terminal_func(Hom_A(x,y)), and Terminal_obj,
   respectively. [Controls](terminal_controls.lpfragment) preserve arbitrary
   terminal-valued functors and neutral terminal objects, and reject wrong
   annotations. This is not global terminal uniqueness or functor eta.

The [typed point reading](point_reading.lpfragment) and [typed higher reading](higher_reading.lpfragment)
compare the cone/index against the original Sigma section in its represented
endpoint presentation. Bound-parameter normalization recovers α, and the
[current higher query](higher_normalform.lpfragment) produces exactly

```text
λ C c y z u v p q alpha beta A Omega, Omega
```

Here A and Ω are unrestricted actual higher inputs in the negative Sigma-Hom
presentation. This is a checked computation on a whole index map; Ω is not
supplied separately to a reconstruction operator. The query does not expand
the full native reconstruction expression. The replay validates this exact
normal-form observation against the checked input snapshot and raw log.

A [removal control](without_index.lpfragment) retains every other change but
removes the weakening index projection. Its point query still normalizes to
α, then the whole-index comparison fails at the intended opaque index.
Thus the successful whole result does not follow from the scalar clauses
alone. Receipt: `20261106T161513Z-339954ce01ac4336ba27a62307fd2b91`.

The earlier composite implementation and the [strict terminal-index trial](terminal_index_unselected.lpfragment)
are unselected. The direct composite s∘Terminal_cart typechecked, but its
whole comparison stopped at the terminal map's intrinsic index. The selected
route completes the existing stable weakening owner instead. It does not
claim a newly proved general weakening/composite agreement. Earlier attempts
and their exact boundaries remain in the evidence inventory.

The [raw point assertion](raw_point_annotation_pending.lpfragment) still
fails to compare its written inferred endpoint presentations. The raw higher
assertion also fails that endpoint-type comparison when checked independently
(`20261106T162754Z-a5f93d9399ce4d3d8573815eaaaf1aeb`). The passing represented
readings and normal-form observations are recorded separately, rather than
relabelling those failures. These remain interface/comparison obligations.

## Qualification

The coupled **279-input scope passes in 258.311s / 1,564,656 KiB**, receipt
`20261106T155922Z-d3818d73422e4d8a8d1e85b57524ded4`. It includes the inherited
268-input scope, constructor controls, whole index comparison, represented
readings and the higher normal form. The focused runtime scope passes in
94.324s / 309,140 KiB before the final pre/right projection companions; the
final coupled scope checks those companions too.

The [warning review](warning_review.json) records 2,866 critical-pair reports
versus 2,852, 181 replaceable patterns unchanged and no parser issue. There
are 19 added and five removed overlap reports. The strict LHS audit has no
unreviewed compound slots; its limited head coverage does not replace direct
review of repeated variables and new constructor patterns. These results do
not certify global confluence or production compatibility.

Serial execution, subject reduction, 180s/2GiB focused and 300s/2GiB coupled
limits, the file cap, no swap and explicit GC settings remain unchanged.
The measured duration is not a controlled performance comparison. No default
resource profile, verification toolchain, active library registry, or
production kernel file changed in this non-library tranche.

## Native boundary and next work

The original native square scope still passes, receipt
`20261106T155008Z-bef2dcd4957f48c29b660d3acf2a9a91`, 123.766s. The original
higher reconstruction still fails at its original tail equation after the
changed-filler control, receipt `20261106T160751Z-7fde42414c5f4b0ca7d72fc818819ef4`,
163.718s. Its inherited closure changes only the candidate core.

The cone supplies a new whole-data input to that same derived graph machinery.
The [independent fixed-source inclusion](graph_reference.lpfragment) is the
existing total-dual Sigma fibre inclusion. The graph and inclusion agree at
objects. Their [whole-Hom comparison](graph_whole_pending.lpfragment) is not
proved. The [more local graph test](graph_higher_pending.lpfragment) stops at
its **first-arrow** comparison, before checking the written higher-cell
comparison; do not report the latter as tested. The original native epsilon
and this new constant-source cone have distinct qualification boundaries.

Next inspect the graph/source-parameter projection order with this constructed
cone input, including the existing [constant-source PathOut conversion](../../base_constant/README.md#generic-constant-source-transformation)
and the identity-graph input. That earlier conversion qualified its whole type
and object readback, not its arrow reconstruction. Do not assume that a fixed-source index or
agreement at objects settles the whole source-parameter assembly. Do not
postulate graph(cone)=inclusion or the native reconstruction inverse as a
replacement for that work. The original whole native U_t, second walking
inverse, remaining nerve comparisons, degeneracies and promotion remain
required outcomes of the consolidated goal.

The reference review found that [Ara–Guetta](https://arxiv.org/html/2503.08832v1)
uses a Cartesian coefficient universe for its Grothendieck construction.
That supports the profile distinction; it does not prove this kernel's
construction or any nerve equivalence.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/pathout_cone_index/replay.py --mode integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/pathout_cone_index/replay.py --mode integration
```

The replay also retains the no-index, raw-reading, graph, original-square and
original-native scopes, plus the earlier pre-projection scope. Negative modes
preserve their actual nonzero outcomes. The selected continuation is this
`integration` mode; prior replays retain their exact historical boundaries.
