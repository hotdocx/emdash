# Whole terminal-join branch comparison

Date: 2026-11-13
Status: qualified non-library whole branch comparisons; coefficient/face comparison open; no production promotion
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [native nonempty face composition](../face_composition/README.md)

This slice supplies the generic branch calculations needed to compare the
independent native and geometric simplex faces. It does not assume a simplex
face equation or claim the whole indexed nerve equivalence.

## Derived whole operations

[Restriction](restriction.lpfragment) identifies the existing coefficient
restriction component with ordinary oplax precomposition, as a complete
functor. Its independent observation retains an arbitrary non-strict
transformation at the restricted object. [Exchange](exchange.lpfragment)
derives the mirror shape-reindexing comparison from the existing mixed
lax/oplax exchange and fixed-precomposition composition law.

For a whole parameterized cone

```text
F : K → C
D : S → PathOut_[K,C](F)
J(F,D) : K → [1⋆S,C]_oplax,
```

[Parameter beta](parameter_beta.lpfragment) derives both complete branch
restrictions of J. The left branch is the constant diagram of F. The right
branch is the mixed exchange of the existing target projection of D. These
proofs add no rule or constructor agreement and do not use the proposed graph
target law below.

## Explicit constant-source graph boundary

The original constant-source graph is a defined composite of the existing
total-duality, section-total and product-projection operations:

```text
η : Const(a) ⇒ G,  G : K → C
graph(a,G,η) : K → PathOut_C(a)
graph(a,G,η)[x] = (G[x],η[x]).
```

Its original object observation and capped target-arrow action pass.
[Whole target reflexivity](constant_graph.lpfragment) and the subsequent
[whole first-Hom reflexivity](target_action.lpfragment) do not join in the
baseline. The latter file's first, capped-action assertion passes before its
whole-Hom assertion fails. This is not a proof of a semantic impossibility.

The [candidate constructor owner](graph_owner.lpfragment) retains the exact
old implementation as a defined body for its complete Hom and capped action.
It gives the public constructor a stable head and the original object beta.
One narrowly typed proof-time constructor law states

```text
π ∘ graph(a,G,η) ≐ G.
```

This law is explicit core structure, not a theorem derived from the baseline
point/arrow controls. No bare graph head unfolds immediately, no expanded
semantic body folds back into a primitive, and no operational symbol accepts
an equality proof. The original transformation remains in every operational
graph projection. The family guard selects the actual PathOut projection.

[Controls](graph_controls.lpfragment) check both Hom observation orders,
the original capped target action, the proof-time/runtime distinction and
rejection of an unrelated target. The target-path file also rejects erasing
the original transformation's component. [Unit observations](graph_units.lpfragment)
prove identity preservation through both general observation orders. Direct
terminal reflexivity fails in the [preserved diagnostic](graph_units_before_terminal_specialization.lpfragment);
the final terminal path specializes the checked general unit proof instead.
It does not add a terminal-only rule or claim a new raw terminal normal form.

[Realizer beta](realizer_beta.lpfragment) specializes the generic parameter
laws to the existing native cone. Its right branch uses the declared graph
target law and the already derived coefficient-target exchange. Its left
branch uses only parameter beta. The endpoints are complete functors for
arbitrary S and C; these are not yet equations between whole coefficient
transformations varying C.

## Evidence and remaining work

[Verification](verification.json) records exact checker/input/resource pins.
All checks retain subject reduction, warnings, serial execution, the 64MiB
file limit, no-swap containment and `o=20,v=1024`.

| Scope | Result | Time / peak RSS |
| --- | --- | --- |
| Whole oplax restriction; actual non-strict transformation component | Passed, 119 inputs | 337.056s / 962,376 KiB |
| Original whole graph target | Failed at the intended reflexivity goal, after exchange checks | 348.376s / 981,248 KiB |
| Generic parameterized join branch beta | Passed, 38 inputs; independent of new graph law | 263.683s / 547,668 KiB |
| Original target action | Capped assertion passes; subsequent whole-Hom path fails | 186.452s / 928,848 KiB |
| Direct terminal unit | General units pass; terminal reflexivity fails | 178.977s / 952,888 KiB |
| Whole actual join-realizer branches, corrected terminal proof | Passed, 96 inputs | 523.044s / 1,098,296 KiB |
| Coupled simplex face/inverse/higher-action scope | Passed, 179 inputs | 511.710s / 1,375,768 KiB |

The actual-realizer receipt is
`20261113T125949Z-5878a46fd4234066b2a5bf1e5573e693`, at 600s/2GiB.
Its three principal import commands account for approximately 178s, 249s
and 57s; their nested import timings must not be added again. The new branch
commands are below the 0.5s reporting threshold. This remains cumulative
checking evidence, not an isolated evaluation benchmark. Resource defaults
and named profiles are unchanged.

The preliminary stable-owner run also passed (184.183s), before removal of
an unused eta pattern variable. It is superseded by the realizer scope. An
earlier parser typo was corrected; the accidentally started owned checker
was stopped and its receipt is explicitly excluded from mathematical evidence.

The failed baselines remain boundaries, rather than being relabeled passing
derivations after supplying the constructor law. The original whole-Hom
diagnostic remains distinct from consequences obtained by congruence from
the new whole law.

The coupled receipt is
`20261113T130915Z-119cb2ff4c4d4d45a4d549c3686a2d3a`, at the existing
1200s/2GiB scope. All 169 parent inputs are retained; only
`native_const_source_graph_prefix.lp` changes. Its protected definitions,
general graph construction and later raw graph view remain intact. The
original native and geometric face definitions, all-dimensional inverse
packages and the native `λ C c y z u v p q alpha beta A Omega, Omega`
normal form are preserved. The first parent import takes 510.63s; the added
proofs and observations finish in approximately one second afterward.

All inherited warning categories, families, heads and locations remain.
There are twelve additional critical-pair reports, all at the new capped
graph action versus identity action: the generic source, four basic duality
presentations, Cat_cart, Catd, Terminal, odd/even duality and the two terminal
triangle Homs. Generic Hom/capped unit paths and the terminal specialization
pass. The raw critical pairs remain; this is not a global confluence claim.
The full inventory is 2,911 critical pairs and 181 replaceable patterns, with
no parser issue. The LHS audit finds no reconstructible compound inferred
slot; separate manual review confirms that the only family discriminator is
the residual PathOut-family condition in the proof-time target law.

The next obligations are compatibility with the native
apex-deletion map and the lifted face maps, followed by the all-word
native/geometric comparison. Whole coefficient agreement, augmentation,
indexed assembly, degeneracies and production/frontend/final integration
remain required. The geometry and native face recursions are unchanged.

Concretely, writing G_S(C) for the existing oplax diagram coefficient and
E_S for the terminal-join realizer, the next two comparisons are:

```text
G_S(tgt) ∘ negative_total_S = native_drop_(G_S)
restriction_(id⋆j) ∘ E_P = E_S ∘ Step(restriction_j),  j : S → P.
```

The first identifies the right-branch endpoint already computed here with
the independently defined native deletion. The second supplies the keep-face
case. Their whole coefficient versions are needed for the native face
induction; fixed-C calculations alone do not supply that upgrade. Neither
equation is introduced as a new axiom in this slice.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_face_comparison/replay.py --mode parameter-beta
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_face_comparison/replay.py --mode realizer-beta
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_face_comparison/replay.py --mode join-integration
```

The modes `original-target-baseline`, `original-target-action` and
`terminal-direct` deliberately reproduce failures at their recorded goals.
`--assemble-only` verifies exact source snapshots without another checker run.
