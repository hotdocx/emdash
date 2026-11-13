# Simplex comparison on whole index Homs

Status: qualified non-library whole index-Hom comparison and geometric face coherence, 2026-11-13; augmentation and family/inverse assembly remain.
Parent: [all-word coefficient comparison](../join_face_words/README.md).

This slice evaluates the checked whole coefficient comparison at an arbitrary
category C, preserving the original native/geometric face functors and level
encoders. The whole coefficient evaluation is staged before specializing the
encoder component paths; it uses no point-to-whole inference.

Writing N_n for the native level, G_n for the existing oplax join-diagram
level, E_n for the original encoder and D_n for its retained decoder, the
checked equations are

```text
G(f) ∘ E_n = E_p ∘ N(f)
D_p ∘ G(f) = N(f) ∘ D_n.
```

The second is derived using the existing fixed-forward inverse-square theorem
and the original all-dimensional inverse data, including degree zero. The
same selected inverses cancel E_n to prove identity and composition for the
independent geometric face maps. The maps are not defined by conjugation.

## Whole Hom-parameter comparison

For I_np = Hom_(Op(SemiDeltaPlus))(n+1,p+1), the actual maps are

```text
post(E_p) ∘ native_face_hom(n,p)
  = pre(E_n) ∘ geometric_face_hom(n,p)
  : I_np → Cart(N_n,G_p)

pre(D_n) ∘ native_face_hom(n,p)
  = post(D_p) ∘ geometric_face_hom(n,p)
  : I_np → Cart(G_n,N_p).
```

These use the existing Cartesian pre/postcomposition operators and complete
index-Hom maps. Their comparison uses the already selected
[reviewed discrete-source reconstruction](../../cube_structural_eta/review_2026_11_12/discrete_reconstruction.lpfragment).
Its `native_path_set_functor_ext` is derived from the explicit PathLift eta
contract; it is not the retired standalone extensionality declaration.
The source is exactly Path(FaceCode(p+1,n+1)), whose object type is set
truncated. The full index category has nonidentity arrows and is not being
identified with a discrete category. The category C and the native/geometric
levels retain arbitrary higher cells.

This does not yet declare whole indexed families or their inverse package.
The formulas cover the actual Homs between all nonempty index objects.
The empty augmentation and its boundary must be accounted for before claiming
a comparison over the complete existing augmented index. Required degeneracies
and production/frontend integration remain open. No new primitive operational owner,
rewrite/unification rule or core coherence field is proposed here.

## Qualification

The qualification imports the complete parent first. It retains the parent's
source snapshots, Ω observation and face-order controls, then checks the
whole-Hom consumers and geometric coherence. The selected existing PathLift
eta remains an explicit assumption boundary. New equality premises occur
only in proof producers, not in encoders, decoders or face maps.

The **210-input scope passes in 379.556s / 1,367,520 KiB**:
`20261113T201211Z-5891cc86642245139255c6fc6ce6a946`.
All 195 parent inputs are retained byte-for-byte. The original Ω observation,
vertex-order controls, actual retained inverse projections, discrete-source
guard and unrelated whole-Hom control pass. The qualified source of the
reused reconstruction interface is checked against the reviewed fragment;
[verification metadata](verification.json) records its digest explicitly.

The parent import takes 379.12s; the new component/inverse/whole-Hom/coherence
proofs finish in less than one second afterward. None of their individual
commands exceeds the 0.5s timing threshold. The existing 1200s/2GiB cumulative
profile retains subject reduction, warnings, serial execution, file limits
and no-swap containment. Normal defaults and tooling are unchanged.

The [warning inventory](warning_review.json) matches the parent exactly:
2,911 critical-pair reports and 181 replaceable patterns, with unchanged
families, heads and locations and no parser issues. This does not certify
confluence or a complete semantic model. No production source or registered
target is changed in this non-library audit.

The [replayer](replay.py) verifies the exact parent and fragments, assembles
the recorded dependencies and runs the guarded check:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_index_homs/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_index_homs/replay.py
```

Next account for the empty augmentation on the existing augmented index,
then assemble the whole families and their inverse package. Keep the
original native/geometric maps and level inverses. Do not treat these Hom
comparisons as an already constructed whole family or complete nerve
equivalence. Required degeneracies and later integration remain open.
