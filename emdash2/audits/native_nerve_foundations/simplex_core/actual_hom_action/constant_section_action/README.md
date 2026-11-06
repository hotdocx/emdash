# Ordinary action of a constant-target displayed composite

Date: 2026-11-06
Status: qualified non-library action continuation; native higher reconstruction and production promotion remain open
Parent: [whole PathOut-cone index](../pathout_cone_index/README.md)
Owner: [computational reassessment](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md)

## Construction and purpose

The derived cone graph reaches a displayed composite whose source and target
families are constant. Its ordinary-functor interpretation already had an
object projection, but no ordinary whole-Hom or capped-arrow projection.
Completing those two projections advances the actual graph consumer.

For an admitted family E:Catd(K), a general displayed map FF:E⇒const(C), and
an actual section s:Π_K E, put

```text
h = FF ∘ s                    : Functor(K,C)
hΣ = projR ∘ Sigma_map(FF) ∘ section_total(s) : Functor(K,C).
```

The [whole factorization proof](factorization_before.lpfragment) derives
hΣ ≐ h before either new rule. It uses the existing section-total/Sigma
presentation, strict Sigma composition, associativity and the constant-section
projection theorem. These use the already selected structural Sigma
introduction/recursion interface. The new proof does not infer equality of
whole functors from their object values. Its standalone arrow computation also checks on that earlier
runtime.

The [owner fragment](owner.lpfragment) is inserted immediately after the
existing ordinary object rule for this displayed composite. The semantic
helper hΣ is defined, not a primitive proxy. The two new projections are

```text
fapp1_func(h,x,y)      ↝ fapp1_func(hΣ,x,y)
fapp1_fapp0(h,x,y,p)   ↝ fapp1_fapp0(hΣ,x,y,p).
```

Both retain the actual FF and s. The nested Catd and constant source/target
heads discriminate this interpretation; the outer inferred category tags are
anonymous. No whole-composite unfolding, new unifier, independent laxity cell,
operational equality argument, graph inverse, or stricter general FF is added.

The [controls](controls.lpfragment) compare whole-first and capped-first
observation with the existing fdapp1_int_hom_fapp0 action and check the
canonical unit. [Nested constants](nested_constant_controls.lpfragment)
remain functor-valued objects in their declared category; a terminal-source
constant functor is not reinterpreted as its inner value without application.
The [graph consumer](graph_arrow.lpfragment) compares the actual cone graph
with the independent fixed-source Sigma inclusion and rejects a changed
filler using the same typed proof-time observation.

## Higher boundary

The original graph test now passes its first-arrow theorem and reaches its
next written declaration. That declaration fails before an inverse is proved.
An [independent positive input test](positive_input_pending.lpfragment) fails
while assigning the raw Sigma cell to the positively oriented nested Hom;
thus this failure cannot be attributed solely to the graph computation.

The [negative presentation](negative_higher_pending.lpfragment) takes the
actual total-opposite of each first-Hom map. Both whole maps typecheck on the
negative Sigma-Hom source. The subsequent equality of their higher images
still fails. The first failed raw declaration prevents its later image declaration from
being checked. Independent image typing remains a next diagnostic; no passing
inverse is claimed.

The next task is the actual next-Hom readback, with the source-cell orientation
and each image type qualified independently. Keep the original native U_t,
second walking inverse, other inverse/index laws, degeneracies and production
integration open. Do not repair an endpoint annotation by postulating the
reconstruction equation.

## Evidence and replay

The whole factorization and its arrow computation pass before the new rules,
receipt `20261106T174024Z-9a2fdff7d3fa4e3abb87cf486236ac6f`, 124.989s. The
focused owner/graph scope passes in 125.978s, receipt
`20261106T181034Z-47c1ba9d4f2b440ba907977aac5494c9`.

The inherited **286-input coupled scope passes in 281.268s / 1,562,740 KiB**,
receipt `20261106T181312Z-45a90b7151b54b1a911814c6abd949bc`, under the existing
300s/2GiB limits. It retains the parent's exact Ω normal-form observation.
Subject reduction, serial/no-swap containment, the 64 MiB file cap and explicit
GC setting remain unchanged. The production kernel, check registry and
verification tooling are unchanged; this is a non-library candidate.

The [warning review](warning_review.json) adds 21 critical-pair reports:
10 comp_fapp0/fapp1_func, 10 comp_fapp0/fapp1_fapp0, and one capped-action
pair. The coupled total is 2,887 versus 2,866; replaceable patterns remain
181 and parser issues remain absent. These are diagnostic counts, not proof
of confluence. The new constructor patterns were also reviewed directly.

The unchanged original graph test has only the core input changed against
its prior failing receipt. It now passes the first-arrow theorem, then fails
its next written input/endpoint declaration, receipt
`20261106T174818Z-7eba6e36c0cc40e4b71d214c64267c7a`. The independent input
failure is `20261106T175905Z-de5c4db3b1cd47af84e117bab529aa2a`. The explicit
negative maps typecheck, while their higher equality remains unresolved,
receipt `20261106T180806Z-686fff750ea4421c8153222bb85c2a40`.

The three [displayed-unit overlap checks](unit_overlap.lpfragment) pass:
the left identity agrees under whole-first and capped-first observation, and
the right terminal identity agrees under capped observation. They finish
before the original native retry fails at its unchanged higher-tail equation,
receipt `20261106T181811Z-578661a267df4ea8951fba013f653d29`, 158.866s. Its
changed-filler control still passes. Only the candidate core differs among
its existing inputs; additional proof/reviewer imports are listed in the
verification record. This failing process is not called a passing native gate.
The final positive focused scope checks the same three unit assertions too:
`20261106T182207Z-4913d1e07d2c4208a459af391e6364c8` passes in 125.841s.
No further coupled run is needed: only this additional diagnostic module was
added after the green 286-input scope; its runtime inputs are unchanged.

Earlier [index-decoder reference](index_reference_unselected.lpfragment)
typechecked but was not selected: the Sigma factorization supplies a simpler
body with a prior whole proof and the actual graph consumer.


```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/constant_section_action/replay.py --mode integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/constant_section_action/replay.py --mode integration
```

[Verification](verification.json) records source pins and receipts. Failed
modes preserve their nonzero outcome; a passed first declaration is not a
passed later declaration. The reference mode omits the owner rules and puts
the factorization definition back in its checked proof module.
