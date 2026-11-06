# Whole mixed-exchange interface

Date: 2026-11-06
Status: qualified non-library candidate under one explicit additional structural coherence; production admission remains open
Parent: [iterated-walking cube audit](../README.md)

Write L(A,B) = Functor_cat(A,B) and G(A,B) = Functor_oplax_cat(A,B).
The existing constructed maps are retained:

```text
S = L(K,G(I,C))
T = G(I,L(K,C))
M : S → T     nerve_mixed_exchange_func
Y : T → S     nerve_mixed_unexchange_func
```

The earlier complete-diagram paths Y[M[D]] ≐ D and M[Y[E]] ≐ E continue to
check on the selected foundations. They do not provide objectwise
extensionality for internal functors. The new [whole readback](readback.lpfragment)
also identifies the entire I-family obtained by transposing M, while its
parameter S remains internal; fixed-coordinate evaluation follows from that
whole path.

## Explicit structural boundary

The general whole evaluation equation still fails direct reflexivity on the
current foundations. The second whole inverse also fails direct reflexivity
when I is specialized to WalkingArrow. These failed attempts are retained as
negative diagnostic modes; they are not evidence of mathematical impossibility.

The [candidate interface](coherence.lpfragment) adds one declared core law:

```text
pre_G(M) ∘ P_G(I,L(K,C),C) ∘ ε_K(C)
  ≐ ε_K(G(I,C)) : K → G(S,G(I,C)).
```

Here ε is the existing whole mixed evaluator and P_G is the existing whole
oplax postcomposition operator. This is a compatibility requirement between
those two separately declared structural operators. It supplies the missing
content of the first whole mixed inverse, rather than proving that content
from the earlier readbacks. Its declaration is a constant proof-time path,
following the existing right-closure beta/eta interface; it adds no runtime
rewrite or unification rule. It has no walking, cube or simplex restriction.

The generic mixed internal-Hom isomorphism is part of the usual biclosed
semantics. See [Ara–Guetta, §§5 and 21](https://arxiv.org/html/2503.08832v1#S2).
That supports the intended contract; it does not certify the repository's
particular implementation. This additional contract is distinct from the
previously user-selected native-arrow eta law. Its production admission and
independent higher-action qualifications remain explicit review obligations.

The existing transposition/reflection reduction derives Y∘M≐id from the new
law. Applying the same result at odd-dual parameters derives M∘Y≐id, without
a second coherence assumption. IsoEvidence and OmegaEquivAlong retain the
actual original M and Y. Their projections compute to those maps.
All proof inputs remain in proof constructions; exchange, curry, encoder and
decoder acquire no equality-proof arguments.

## Reuse and replay

The extension reuses the earlier geometric programs, retaining current
observer and realizer owners through a two-import bridge. It reinstates three
already checked fragments at their original owners: whole postcomposition
evaluation, mixed-evaluator shape naturality, and raw Gray-profile inclusion
identity/composition. These are separately inventoried in the parent manifest;
the copied core remains unchanged. They are not newly invented inverse laws.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode mixed-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode mixed-integration
```

`mixed-evaluation-pending` and `mixed-walking-pending` reproduce the earlier
failed reflexivity attempts without importing the new coherence. The original
`construction` and `integration` modes retain their original input snapshots
and do not add the mixed coherence. Independent readbacks and retained lax
comparison controls are loaded before that declaration.

## Qualification and limits

| Scope | Outcome | Time | Receipt peak RSS | Receipt |
| --- | --- | --- | --- | --- |
| General evaluator reflexivity, 74 inputs | Failed at the intended whole equation | 247.592s | See receipt | `20261106T223400Z-a2934e97cb634cb7b92c6c78b46d3222` |
| Walking inverse reflexivity, 74 inputs | Failed after the new whole readbacks | 263.384s | See receipt | `20261106T224118Z-593c98b6e97244acbee37e357ecd1c7d` |
| Structural candidate, 76 inputs | Passed | 256.190s | 1,223,464 KiB | `20261106T224855Z-31cf796efccb43ee8285f9d9a926d434` |
| Coupled cube/graph scope, 81 inputs | Passed | 268.519s | 1,205,400 KiB | `20261106T225400Z-732dbbcffe4746679dc065fcc659094b` |

The positive scopes use subject reduction, warnings, serial execution,
450s/2GiB, a 64MiB file cap, no swap and `OCAMLRUNPARAM=o=20,v=1024`.
No global default or memory limit changed. The actual M/Y projections and
wrong-inverse-carrier negative pass. The independent pre-eta Omega normal
form is still checked by the replay. New proof declarations introduce no
rewrite clauses; the strict LHS advisory audit reports zero clauses.

The two positive scopes have identical warning-family and term-head
inventories: 2,601 critical pairs and 181 replaceable patterns, with no parser
issue. The eight family kinds newly visible against the smaller cube scope
all occurred in the historical mixed scope. They concern the restored raw
profile/image identity and composition projections and postcomposition's
intrinsic-cell observations. The parent manifest inventories them individually.
These inherited overlaps remain a promotion obligation, not a confluence
certificate. The new constant coherence itself creates no overlap.

The original cube replay's assembly still matches its prior 57-input
snapshot. Thus this candidate is an explicit additional interface mode, not
a silent change to the earlier core assumptions or qualification.

The next construction must apply this interface to the actual left curry and
uncurry maps, then to the fixed-bracketing geometric cube recursion. Neither
geometric closure, the geometric/native inverse, simplicial reconstruction,
common-index coherence nor production promotion is supplied by this contract.
