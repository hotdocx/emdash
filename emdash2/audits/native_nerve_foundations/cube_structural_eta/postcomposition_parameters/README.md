# Whole postcomposition parameters and the cubical coefficient recursion

Date: 2026-11-12
Status: qualified non-library parameter laws and all-degree coefficient recursion; later all-word continuation qualified; common-index assembly and promotion remain open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [derived shape and walking suffix laws](../shape_naturality/README.md)

## Exact structural boundary

Write L(A,B)=Functor_cat(A,B), G(A,B)=Functor_oplax_cat(A,B), and
P_I(A,B) for the existing whole lax postcomposition owner. Its objects are
the ordinary fixed postcomposition functors. Its transformation components
and directed naturality cells are the existing prewhiskering and extracted
post/left cells; general lax parameters are not made strict.

[The candidate core](core.lpfragment) supplies two whole constructor
agreements, retaining every category and the actual strict functor F:

```text
P_I(A,C) ∘ pre_F = pre_(post_I(F)) ∘ P_I(B,C)       (F:A→B)
post_(post_I(F)) ∘ P_I(A,B) = P_I(A,C) ∘ post_F     (F:B→C).
```

These are new, equality-valued core contracts on the existing owner. They
are not derived from its fixed-object projection rules, nor are they new
nerve, face, tensor or inverse axioms. Operational maps accept no path
arguments. The agreements themselves add no rewrite/unification rule and do
not change the default transformation profile. The separate generic projection
repair is described below. The [before control](before.lpfragment)
records that direct whole reflexivity does not already supply these laws.

[The opposite-profile laws](oplax.lpfragment) are derived by the existing
OddDual operation and its composition paths, rather than separately assumed.
Together with the previously derived left-coevaluation square and fixed
pre/postcomposition interchange, they give the actual whole
[left-curry source and coefficient laws](left_curry.lpfragment).
The 226-input check passed in 418.058s / 1,628,528 KiB, receipt
`20261107T125915Z-1de542e06dd54e23ab760f00d1cdfcf3`.

## Independent projection review

The [original runtime observations](runtime_observations.lpfragment)
import the old owner and its controls, not the new coherence contracts. The
first source-route observation on a general lax transformation passes; the
following nested observation on an unconstrained modification Ω fails to
normalize to the expected component. The failed check is retained as receipt
`20261112T205227Z-630780da65c14346962cadaece42f61f` (185.899s / 522,352 KiB).
This failure has not been changed into a claimed runtime computation.

The [small trace](modification_trace.lpfragment) inspects the two original
projection routes. The [whole component proofs](components.lpfragment) instead
use only the old fixed postcomposition component and evaluator laws to compare
the resulting complete maps L(B,C)→C. The 19-input check passes in 163.807s /
523,732 KiB, receipt `20261112T210554Z-8dc9f8212e94481498f2ef2a4bb6b20e`.
They do not import or use the new source/target contracts. An independent F
retention control distinguishes the intended evaluation point from another
functor's point. These whole comparisons and literal nested Ω normalization
are distinct obligations.

The trace isolates the latter gap at ordinary fixed prewhiskering's next Hom,
not at the new parameter contracts. The
[candidate projection repair](prewhisker_components.lpfragment) supplies the
whole component functor at that existing owner and its measured capped-order
companion. Both retain the actual modification and precomposing functor; neither
mentions nerves or changes a lax square into an equation. The first owning
position, before off-diagonal identity computation, failed subject reduction
in 5.447s (`20261112T211047Z-99c25ca960e54d6fa82f85429db4ef08`). The candidate
is checked immediately after that required generic unit rule. No
subject-reduction flag was disabled and no new unit law was added.

The **21-input focused repair passes in 167.568s / 520,072 KiB**, receipt
`20261112T211227Z-433b18a9399c474583afd25fda9b23e3`. The unchanged original
runtime assertions now pass. All four trace terms normalize to

```text
λ I A B C F H K epsilon theta Omega D i,
  tapp0_hom_fapp0 (fapp0 F (fapp0 D i)) Omega.
```

The whole component proofs remain valid, and the unrelated transformation,
unrelated F, and non-strict transformation controls remain. The warning
categories, rule families and term heads match the 19-input before scope:
2,543 critical-pair reports and 181 replaceable patterns, with no parser issue.
This is focused interaction evidence, not a confluence certificate.
The [new projection controls](prewhisker_controls.lpfragment) additionally
exercise whole/capped order, identity and vertical composition; they pass in
the coupled check below.

## First all-dimensional consumer

[The coefficient recursion](coefficient_naturality.lpfragment) proves, by
internal Nat induction, for the original operational comparison Rₙ:

```text
walking_mapₙ(F) ∘ Rₙ(C) = Rₙ(D) ∘ post_(Qₙ)(F),    F:C→D.
```

It first proves naturality of the actual walking shift, then the positive
geometric recursion, and finally the genuine terminal zero case. The maps,
shapes and encoder/decoder definitions are unchanged. This is a prerequisite
for the endpoint cases of all-word geometric/walking compatibility, not an
assumption of that compatibility.

The **235-input coupled scope passes in 341.513s / 1,612,716 KiB**, receipt
`20261112T211548Z-db2fe44f7f57402dbb3703e499724c06`. It contains every input
of the preceding 223-input suffix scope; the only changed shared source is
the two-clause generic prewhiskering repair in the copied kernel. Both
left-curry parameter laws, the new coefficient recursion, all original inverse
and face consumers, the four small modification normal forms, the native Ω
normal form, and the independent-input controls pass together.

Warning categories, families, heads and mapped locations match the 226-input
pre-repair constructor scope exactly: 2,932 critical-pair reports and 181
replaceable patterns, with no parser issue. Relative to the 223-input parent,
there is no added category/family/head, and four fewer existing dual/composition
reports. These are different import scopes; no confluence improvement is
inferred. The source map accounts for the 19 inserted kernel lines.

All checks retain subject reduction, serialization, the 64 MiB file limit,
no-swap containment and `o=20,v=1024`. The focused scopes use the established
450s/2GiB profile; the coupled scope retains 1200s/4GiB, with 21,003 MiB host
memory available before launch. Defaults and named profiles are unchanged.
The coupled time is dominated by imports. New positive proof commands stay
below the 0.5s reporting threshold; the F-retention negative takes 4.79s.

The rule scanner reports zero clauses for these patterns, so its result is
not coverage of this change. Manual review checks the ordinary identity-family
Cat discriminator, inferred-slot underscores, the whole semantic owner and
the measured capped companion. No new runtime head, nerve-specific rule,
operational proof payload or strict-naturality exception is introduced.

## Replay

The [source-pinned manifest](../verification.json) retains the previous modes
unchanged and adds the exact before/after scopes:

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode postcomposition-parameters-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode postcomposition-parameters-integration
```

`postcomposition-components-before` replays the independent whole component
proofs on the unmodified parent kernel. `postcomposition-left-curry` replays
the constructor-relative parameter proof before the generic projection repair.
`postcomposition-runtime-before` intentionally exits with the original nested
modification assertion failure; `postcomposition-projection-before-units`
intentionally exits with the rejected early-position subject-reduction failure.
They are historical controls, not selected positive targets.

## Later continuation and remaining scope

The [first-axis/word continuation](../first_axis/README.md) now closes this
slice's former first-axis and all-word geometric/native obligations. It adds
one explicitly recorded generic evaluation agreement and a symmetric generic
postwhiskering projection repair, while deriving the axis and word laws.
This audit's earlier modes and source pins are unchanged.

Whole common-index assembly, simplicial coherence, remaining degeneracies,
raw higher computations and production/frontend/final integration remain
required. Neither slice silently assumes a whole nerve comparison or a
whole inverse for internal mixed exchange.
