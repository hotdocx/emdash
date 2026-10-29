# Internal recursive geometric-to-native simplex decoder

Date: 2026-10-29
Status: isolated all-dimension recursive decoder qualified relative to structural parameter profiles; decoded native triangle and original filler readback qualified; inverses open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Predecessor: [pointed observer and reverse join map](../pointed_observation/README.md)

Write H_n for the independently constructed positive native coefficient,
S_0=WalkingArrow and S_(n+1)=Join(1,S_n). The decoder is a whole coefficient
transformation, built by the existing dependent Nat eliminator:

```text
Ψ_n : G_(S_n) ⇒ H_n
Ψ_0 = the existing walking observer
Ψ_(n+1) = Step(Ψ_n) ∘ reverse(S_n).
```

The components define geometric-to-native maps at every positive dimension.
Degree zero uses the existing whole evaluation at the unique terminal vertex.
Whole Hom and next-Hom action remain generic fapp1 projections of these maps.
No inverse equation or caller-supplied equality/filler is an input.

The two new [parameter admissions](admission.lpfragment) are explicitly
structural: Cartesian C-naturality of the existing walking observer and the
actual reverse join map. Their component projections retain those original
bodies. This mirrors the forward encoder's recorded parameter boundary;
it is not a derivation of full coherence from fixed-C computations.

The [decoder](decoder.lpfragment) is an actual recursive definition, not a
primitive inverse. The [qualification](qualification.lpfragment) checks its zero/walking/successor computations, positive-dimensional whole
C-naturality and iterated Hom action. It also constructs the reverse image
of the existing genuine 3-cell geometric family; the changed-input control
concerns retained symbolic input, not faithfulness or an inverse theorem.
Reconstruction, structural coherence and index compatibility remain open.

The [degree-two readback](triangle_readback.lpfragment) relates the actual
recursive output to the native triangle consisting of its evaluated apex
and outgoing-path arrow. Its equality is derived by congruence from the
existing walking-observer computation; no new equation or proof field is
added to an operational constructor. The resulting triangle's filler
runtime-projects to the image of the original extracted join cell. This
connects the recursive map with the actual native directed filler, beyond
its type or symbolic changed-input control.

The walking base is an exact prefix of the already qualified
`audits/native_nerve_foundations/walking_observer.lp`, stopping before its
independent tensor-coordinate consumer. Its default-lax admission and square
cell remain the original internal-action construction. No replacement
walking theory or additional caller proof is introduced.

The **122-input qualification passes in 139.553s / 1,210,100 KiB**,
receipt `20261029T192918Z-b65262c8c43c40199923a1647faf61a3`.
The same-order existing dependency scope passes separately in 107.577s
(receipt `20261029T193410Z-0fcfcb220e19409b9d2d3c493169f554`).
The new 3-cell changed-input normalization takes 27.20s; the recursive
constructors and whole action declarations are not the dominant new cost.
Retain this measured consumer cost for performance review; do not mistake
an explicit larger fixture for a core-wide slowdown or raise default limits.
The final **123-input triangle scope passes in 129.534s /
1,225,508 KiB**, receipt `20261029T193734Z-a34c0aa2471046459630890535f4ac53`.
Both selected scopes have exactly the same warning inventory as the
same-order dependency baseline: 2,553 critical pairs, 181 replaceable
patterns, no parser issues, and no new owner/rule-family warnings.
Production sources are unchanged.

Working package: `emdash2/tmp/probes/native_nerve_foundations/simplex-core-mxb21lb4`.
The selected target is `native_join_decoded_triangle.lp`; the preceding exact
111-input join-readback receipt is the unchanged baseline. The candidate uses
the established 180s/2GiB coupled-scope profile with subject reduction,
serialization, file limits and no swap preserved. No source is promoted.

## Replay and next core boundary

Use the parent replay with `--mode join-decoder-triangle` for the selected
result, `--mode join-recursive-decoder` for all-dimension maps/parameter/Hom
qualification, or `--mode join-decoder-dependencies` for the same-order
baseline. Exact source hashes, extracted-prefix provenance, runtime flags
and receipts live in the parent verification ledger.

Both native/geometric directions now exist at variable dimension. This does
not establish their composites as identities: the walking second inverse,
join reconstruction, mixed-evaluation/closure cancellation, structural
coherence, index actions and promotion remain open. Return to the shared
reconstruction boundary, including the recorded cubical walking gap, before
expanding degeneracy theory. The preceding failed unit reduction and proved
Sigma identity agreement remain available at their original owner.
