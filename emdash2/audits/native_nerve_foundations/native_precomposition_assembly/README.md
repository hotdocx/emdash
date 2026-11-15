# Native precomposition image and its dependent endpoint

Status: derived native image and mapped-tail proofs; the final endpoint
comparison H[t] ≐ Z remains open. No kernel or inherited implementation
source changes.
Parent: [whole represented base change](../represented_basechange/README.md).

## Checked construction

The existing whole precomposition intertwiner gives, for F : A → B,
G : I → A, h : p → q and d : G[q] → v,

```
F₁(precomp_G(h,d)) ≐ precomp_(F∘G)(h,F₁(d)).
```

`image.lpfragment` derives this by evaluating the existing whole comparison.
It does not install another functor-action or composition rule.

The exact native application retains the frame G, index objects, moving cell
and tail d extracted from the original reconstruction. It proves

```
H[t] ≐ precomp_(B∘G)(h,B₁(d))
B₁(d) ≐ (b,α).
```

Here B is the total-dual Sigma base-change map. The original whole frame
equation B∘G ≐ G_target is also retained in the source presentation consumed
by these formulas. `build_native.py` reproduces the native references from
the pinned normal form. No independently chosen filler replaces the original
one, and the operational maps receive no equality-proof arguments.

## Source presentation and proof staging

The original pullback Hom action keeps the source family
`hom_id(w) ∘ F`. The first attempted dual-map presentation used `hom_(F,w)`
in its internal category arguments instead. At an opaque F these agree; after
F specializes to the native composite, associativity hides the corresponding
comparison from the unifier.

`native_precomp_total` preserves the original composed source in the dual
map's internal arguments. Its agreement with the preceding map, its whole
frame equation and the reindexing of that equation are derived before F is
specialized. The mapped-source readback then agrees with the original H[t]
modulo bound-variable names. The readback script is a diagnostic comparison
of printed, domain-elided syntax, not a type checker; Lambdapi separately
checks the expressions and the native image proof.

This is value-preserving proof staging. No source argument is erased, no
injectivity of F is assumed, and no new primitive, rewrite or unification
rule is introduced.

## Why the endpoint proof is still open

The final proof tried to rewrite B∘G to G_target inside
`precomp_(B∘G)(h,B₁(d))`. After correcting explicit composition categories,
the rewrite tactic finds the whole-map equation. Its generated motive then
has an arbitrary functor z, while the supplied tail and result carrier still
have the original endpoint types. The outstanding constraints include
`z[q]` versus the original mapped source, and the result Hom carrier at
`z[p]` versus the fixed native ambient carrier.

Thus ordinary substitution under this dependent operation is not a completed
proof. The failed `boundary` mode records those constraints; none is admitted
or converted into an operational proof parameter. The earlier failure to
find a syntactic subterm is superseded by this dependent-typing boundary.

## Next consumer

Use the already-proved whole represented-frame base-change law as a narrowly
typed proof-time comparison at its existing owner, so the dependent
precomposition consumer can use the appropriate endpoint presentation.
Retain the actual base-change map, represented Hom parameters, evaluator,
common reindexing and tail. A comparison must not equate arbitrary prefixes
or erase differing fillers. The earlier whole derivation remains independent
evidence for the proposed view; adding such a view still requires its own
owner-position, noncollapse, warning and coupled checks.

This is a proposed computational-interface step, not a new axiom already
installed here. Do not add a new operational cast, Sigma eta or supplied
comparison cell. After H[t] ≐ Z is established, combine it with the retained
Sigma-action and mapped-unit proofs to finish the original higher-cell
readback. Degeneracies and production/frontend integration remain open.

## Evidence

`verification.json` records the native positive scope, the deliberately
failing final endpoint proof and the original pre-staging failure. All shared
source bytes remain unchanged. Carry the parent 518-input qualification;
there is no kernel change justifying another aggregate. Warning and replay
details are in the accompanying records.

The complete 85-input native scope passes in **183.957s / 1,063,568 KiB**,
receipt `20261115T062749Z-4cc8a0f623d547b7b2e9b43aca833853`. The generic
image proof passes in 90.712s. The final endpoint attempt fails at its
dependent rewrite motive in 178.942s. Native warning categories, locations,
term heads and rule families match the parent exactly: 2,219 critical-pair
reports and 178 pattern reports, with no parser issues. This does not
establish confluence or production promotion.

```
python3 replay.py --assemble-only
python3 replay.py
python3 replay.py --mode boundary
python3 replay.py --mode before
python3 build_native.py
python3 check_readback.py
```

The latter two checker modes intentionally fail at their recorded boundaries.
Native scopes use the measured 450-second/2-GiB profile; the generic image
proof uses 180 seconds/2 GiB. Subject reduction, serial execution, no swap,
64-MiB file limits and the recorded GC settings remain enabled. Defaults are
unchanged.
