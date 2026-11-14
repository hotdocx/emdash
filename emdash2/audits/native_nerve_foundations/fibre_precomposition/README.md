# Represented fibre precomposition

Status: qualified non-library native endpoint comparison and coupled scope,
2026-11-14. Non-library audit; production is unchanged.
Parent: [whole represented Sigma comparison](../represented_sigma_frame/README.md).

## Construction and actual consumer

For arbitrary W and q,r, let B = Hom_W(q,r), P = PathOut_W(q),
and I_r : B → P be the existing fibre inclusion, I_r(a) = (r,a).
The parent derives the whole comparison N_qr ≐ O(I_r) for the actual
negative represented-Sigma map N_qr. O denotes total duality.

For h : a → b in B, contravariant precomposition along O(I_r) takes the
canonical transport from (q,id_q) to (r,a) to the pair (a,h) in the incoming
total at b. `canonical.lpfragment` derives this calculation through the
existing raw-composition view and Sigma composition; it adds no Sigma eta.
The unchanged-core check passes in 223.289s.

The direct whole comparison is not automatic on the parent (108.083s,
expected failure). A derived proof-time view of the complete represented
composite makes it available (116.019s). Its full prefix, base, represented
family, identity evaluation and total variance remain residual conditions.
The view is justified by the independently checked parent proof, not by
matching object observations.

That view alone does not work inside the stable precomposition head
(224.724s, expected failure). Two sufficient congruences at the existing
whole and capped precomposition owners compare their functor and endpoint
arguments while requiring the same actual input arrows. They neither assert
injectivity nor cancel functors. Whole/capped contextual use and the derived
pair comparison then pass (244.141s).

`native.lpfragment` specializes this generic proof to W = LaxArrow_cat(C).
Its left side is the exact previously extracted native Sigma endpoint; its
right side is the actual square paired with the original moving higher cell.
This is a use of the real native endpoint, not an independently chosen proxy.
The combined focused scope passes in 238.979s / 1,038,356 KiB, retaining 76
source inputs. Controls reject an arbitrary evaluation prefix, an arbitrary
endomorphism substituted for the identity, a changed higher cell and the
wrong duality. The whole comparison is proof-time only; its runtime conversion is deliberately absent.
The separate guard-formation control (134.104s) first types both altered
whole maps, then rejects their equalities. This excludes a false negative
caused merely by an ill-typed test expression.

## Boundary

All three additions are proof-time unification views of existing comparisons
or sufficient congruences. Runtime representations are unchanged. No
operational symbol carries an equality proof, and no new structural axiom,
Sigma eta, functor injectivity or pointwise-to-whole extensionality is added.

A proved endpoint comparison does not by itself qualify the complete
moving-higher-cell reconstruction. The unchanged original consumer still
fails in 240.569s / 1,274,896 KiB on this candidate. Its later Sigma-map action
and preceding mapped-identity term remain; this is not a typing failure of
the new endpoint theorem. The parent already supplies the mapped-identity
comparison separately.

Next apply the endpoint comparison at the existing Sigma Hom-action owner.
Its whole and capped rules still require literal source/target pairs; a
proof-time equality of an endpoint does not trigger those runtime patterns.
Review a staged whole-action comparison before changing those constructor
guards. Do not assume arbitrary Sigma eta or replace the original higher-cell
consumer by the newly passing endpoint theorem. Required degeneracies and
production/frontend integration also remain open.

## Evidence and replay

`verification.json` records the exact checker, source hashes, receipts,
resource settings and expected outcomes. Failed baseline and view-only modes
are intentional diagnostics. `replay.py --assemble-only` reconstructs and
verifies the selected scope without starting a checker; omit that flag for
the bounded run. The three core stages preserve the independent no-rule
proofs and allow the necessity of each comparison layer to be replayed.

The coupled scope passes in **578.022s / 1,381,604 KiB**, receipt
`20261114T233735Z-c7fbfe4620b94964972920546375b872`, with 506 source inputs.
All 494 parent inputs are retained; only the copied core changes among them.
The original higher Omega observation and composition normal form remain.
The warning inventory has the same mapped locations and rule families as the
parent: 3,074 critical-pair and 181 pattern reports, with no parser issues.
This is interaction evidence, not a confluence claim. No unrelated repository
aggregate is required for this audit tranche.

All checks use the pinned checker with subject reduction, serial execution,
2 GiB memory, no swap, 64 MiB file limits and the recorded OCaml GC settings.
Focused native checks use 450 seconds because their imports already require
about 200 seconds; the cumulative coupled scope uses 1,200 seconds at the
same 2 GiB memory cap. Neither changes the repository defaults.
