# Total-duality extraction review

Date: 2026-11-05
Status: exact whole intrinsic formation and coupled comparison support qualified; runtime extraction and native reconstruction remain open
Parent: [strict-input intrinsic index cell](../strict_index_cell/README.md)
Evidence: [checked inputs, operations, outcomes and receipts](verification.json)
Native audit runtime baseline: `ca3c7ad3`; unchanged by this review

## Qualified proof support

Two small proof files use the accepted audit source without any candidate rule:

- [Whole comparisons through total duality](inputs/native_total_post_paths-a8511a6e8845.lpfragment)
  apply the existing total functor to the already checked strict post/left
  reading, including a subsequent arbitrary postcomposition. The comparison
  remains between complete functors.
- [The scalar projection](inputs/native_strict_post_point_path-63660d8b614a.lpfragment)
  evaluates that original whole strict-post law at an arrow. It compares the
  off-diagonal action with the retained precomposition presentation of the
  same strict post/left action.

These are ordinary proof outputs. No equality argument is added to an
operational symbol. The proof-only scope passes **7 inputs in 65.680s /
269,668 KiB**, receipt `20261106T000159Z-f476015e9ef64f5ba2012982ed52217f`.
Its core hash is exactly the accepted runtime hash. Its complete warning
inventory, including locations and rule families, matches the prior focused
scope: 2,014 critical-pair reports, 176 replaceable patterns, no parser issues.
Those are focused-scope counts, not the larger coupled-scope counts.

## Unselected experiments

The whole ordinary total-duality operator restricted along inclusion does
not currently compare with the included Cartesian operator. Adding broader
compatibility views did not by itself type the proposed extraction body;
those views were removed from the minimal experiment and are not adopted.

The minimal bridge uses the actual Hom action of TotalOp_cart_func_func on
a strict input. With the derived comparisons reflected at their consumed
owners, its whole body typechecks. The first runtime projection attempt
fails subject reduction at the scalar observation. The scalar comparison
and sufficient fixed-postcomposition congruence make that attempt type
preserving, but it then fails an existing strict total-dual unit assertion.
No check was run with subject reduction disabled.

The computed unit forms are:

```text
candidate: id at opposite-postcomposition of F[p] and ε[y]
existing:  id at the off-diagonal action ε[p].
```

They express the same conventional pre/right reading mathematically, but
the runtime owners differ. Changing the generic strict identity anchor to
the target did not repair the observation: both traces retained the same
pair of forms. That anchor change is also unselected. This review does not
weaken the existing runtime acceptance test.

The isolated native diagnostic deliberately omits the already failing unit
reviewer, solely to reach the original reconstruction equation. It retains
the original higher-input noncollapse test and still fails the required
higher-tail equality in 114.567s, receipt
`20261105T235614Z-66fcca2abf7445508404600aab8fbccf`. This is a diagnostic
failure, not qualification evidence. The bridge neither closes the native
requirement nor preserves all existing computations, so it is set aside.

## Whole whisker construction and boundary qualification

The new construction uses the original extracted cell, instead of selecting
an identity through the Cartesian presentation. It is checked on the
unchanged accepted runtime.
Writing O=TotalOp_cat, for strict F,G:A→B and a conventional lax ε:F⇒G:

```text
g : Z→Y,  f : Y→X
λ_ε(g) : G[g] ∘ ε[Z] ⇒ ε[Y] ∘ F[g].
```

`native_laxity_post_whisker` uses the existing precomposition telescope's
action on λ_ε(g), followed by prewhiskering with G's whole Hom action. Applying
total duality gives `native_total_post_whisker`. Its entire f-variable is
internal, with reference boundaries

```text
a(f) = G[f] ∘ G[g] ∘ ε[Z]
b(f) = G[f] ∘ ε[Y] ∘ F[g]

positive comparison: a ⇒ b
total-dual comparison: O(b) ⇒ O(a).
```

The general component computes to the actual horizontal whiskering of
λ_ε(g) by G[f]. At f=id it computes to the original extracted cell; an
unrelated parallel cell is rejected. No comparison-cell input, inverse,
equality argument, primitive or kernel rule is added. The **4-input scope
passes in 62.411s / 276,044 KiB**, receipt
`20261106T003452Z-7bfc514c667345ba9801743800376016` (`whole-whisker`).
The first draft's malformed negative control compared different dependent
endpoints; its failed receipt remains distinct from this passing correction.

Both complete boundary factorizations **before duality** are derived from
existing precomposition and strict-functor intertwining paths. That
**5-input scope passes in 56.810s / 277,244 KiB**, receipt
`20261106T004147Z-13ae847567eb4fb3bf899d0e618af3ca`
(`whisker-positive-boundaries`). Both unchanged-runtime scopes have the same
complete warning inventory as the earlier focused proof support.

The whole dual-Hom family comparison also checks. Its transport projection
does not compare by direct reflexivity on the accepted source. An isolated
proof-time view at the existing family owner compares O(pre_F(p)) with
post_O(F)(p), retaining the actual arrow and both runtime heads. Its
wrong-arrow and runtime-distinction controls check. With that **unselected
projection view**, both complete total-dual boundary equations have checked
proof bodies: **8 inputs in 49.708s / 278,876 KiB**, receipt
`20261106T004854Z-96ae596f8ba942898d195559a39c518e`
(`whisker-whole-boundary-paths`). Warning inventories agree after mapping
the insertion's line shift. This is a declared action-level projection view
of the whole family equation, not a theorem inferred from object values.

**Before the context views below, direct intrinsic formation failed at the
two composite boundaries.**
Having their proof bodies does not automatically make those expressions
convertible. The scalar attempt also needs explicit total-dual categories
at `fapp0` and `tapp0_fapp0`: the inferred version introduced invalid
Hom=O(Hom) constraints. Supplying those categories removes that ambiguity
but leaves the two genuine endpoint comparisons. These failures are
preserved as `whisker-actual-before`, `whisker-projection-actual`,
`whisker-cell-inferred` and `whisker-cell-explicit`.

## Generic context views and exact intrinsic formation

The two missing context comparisons now have generic proofs before their
views are installed: total-dual precomposition accumulation, and the
strict-functor intertwining equation followed by a fixed arrow. They are not
restricted to components of a particular transformation. Their proof-time
views retain the full acting functor and every arrow; changing the composite
arrow or the retained fixed arrow is rejected by the controls.

With these two views and the total-Hom transport projection, the derived
whole comparison **has the exact existing intrinsic source and target**.
Its definition contains no equality argument or cast. The focused
`whisker-context-actual` scope passes in 52.256s; the earlier generic proofs
pass in 46.954s without the two new context views.

The coupled `whisker-context-integration` scope passes **244 inputs in
202.028s / 1,539,312 KiB**, receipt
`20261106T012649Z-38e3eb5fcff041de8bb2005490e95ea5`. Its complete warning
inventory matches the preceding coupled scope after mapping the 44 inserted
lines: 2,802 critical-pair reports, 181 replaceable patterns, no parser
issues. The preceding scope had 233 inputs and took 160.241s; these are
different cumulative scopes, not a controlled performance comparison.
The explicit 300s/2GiB coupled profile and all safeguards are unchanged.

This qualifies **non-library audit comparison support**, including the
previously unselected transport-projection view. It does not install any
runtime extraction rule or promote production source.

## Runtime attempts and the remaining observation issue

Two runtime candidates use that now-typed whole comparison at the existing
whole and capped intrinsic owners. Both preserve subject reduction, but
neither is selected:

- The original fixed-precomposition body preserves the inherited strict
  total-dual unit and the general identity observation. Whole base-identity
  normality fails: the result retains a `TotalOp_transf` of an identity at a
  stable precomposition object, while the expected endpoint uses composition.
- The alternative uses the existing identity-first horizontal composition.
  The whole base-identity forms then agree, but the inherited strict unit
  fails: the actual extraction gives identity at opposite postcomposition
  instead of the original off-diagonal action. Direct positive and total-dual
  reference components still give the expected original strict cell. Thus the
  direct-reference and intrinsic observation routes must be isolated; changing
  the global identity convention is not justified by this result.

The original-body native retry retains the original noncollapse control and
fails reconstruction in 110.988s, receipt
`20261106T011548Z-234edb8d541240dfa7f8ad0c56ba9f7f`. Its printed residual
equation is byte-identical to the accepted-runtime failure. This printout is
not a normal form and does not by itself identify a missing computation.
A separate full normalization diagnostic failed allocation under the unchanged
2GiB cap in 143.629s, receipt
`20261106T012129Z-cb4af1beb12242258cd50c0a61157a84`. It produced no completed
normal form and supplies no mathematical counterexample.

Next compare the direct reference, whole intrinsic projection and capped
intrinsic projection on the same strict input in a small scope. Resolve that
concrete observation-order discrepancy before another native reconstruction
retry. Do not repeat full native normal-form expansion, infer missing rules
from unreduced printed terms, supply an inverse or change global identity
anchors. Production, main and the accepted runtime remain unchanged.

## Replay and ownership

The replay reuses the pinned parent mode and preserves each tested source
variant using small fragments and exact input hashes. It does not retain a
second whole core file. Candidate modes preserve the actual failure status;
`--assemble-only` checks reconstruction, not mathematical success.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode proof-support --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode unit-regression --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode native-isolated --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode whole-whisker --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode whisker-whole-boundary-paths --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode whisker-context-integration --assemble-only
```

The 180s/2GiB focused profile, serial guard, 64MiB file limit, no-swap policy
and pinned checker are unchanged. Admission-only status 75 is separate from
a checker result. Production, main, book and frontend pins are untouched.
Whole native reconstruction, the second walking inverse and the remaining
nerve obligations remain open.
