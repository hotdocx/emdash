# Right-closure view of geometric left currying

Date: 2026-11-06
Status: qualified non-library tensor-body and whole parameter-family reconstruction; actual whole-map comparison remains open
Parent: [mixed-exchange candidate](../mixed/README.md)

This continuation applies the qualified mixed inverse to the existing
geometric uncurry construction. It adds definitions and proofs only. It
reuses the previously declared right-closure target naturality and its
derived profile-restoration path; no new structural law is declared here.

Write L(A,B) = Functor_cat(A,B), G(A,B) = Functor_oplax_cat(A,B),
J for the explicit Gray-profile inclusion and A for canonical readmission.
For an arbitrary whole family H : K → G(I⊗ᴿB,C), the new curry presentation is:

```text
H
 → shape_oplax(H)                          : I⊗ᴿB → L(K,C)
 → curry_R(shape_oplax(H))                 : I → GrayHom_lax(B,L(K,C))
 → J ∘ curry_R(shape_oplax(H))              : I → L(B,L(K,C))
 → shape_lax(…)                            : B → G(I,L(K,C))
 → Y(K,I,C) ∘ shape_lax(…)                 : B → L(K,G(I,C))
 → shape_lax(…)                            : K → G(B,G(I,C)).
```

Call this family Cᵣ(H). The [implementation](family.lpfragment) derives:

```text
UncurryTensor(Cᵣ(H)) ≐ shape_oplax(H)
UncurryFamily(Cᵣ(H)) ≐ H.
```

Both Uncurry operations are the existing constructed operations. The first
path identifies their entire tensor-source functor into L(K,C); the second
recovers the whole K-family, including its arrow and higher action. H is not
replaced by an unrelated parameter diagram. No operational constructor
receives a comparison proof.

The derivation first stages the existing whole double-exchange path, then
uses M∘Y≐id. The already derived A∘J≐id on the explicit Gray profile restores
the right-curried family. Existing right-curry reflection recovers the tensor
body, and the final double exchange recovers H. It does not assume the
opposite profile composite J∘A≐id on the ordinary lax functor category.

The initial inline attempt failed because the nested exchange was not
implicitly identified with its simplified presentation. The staged version
uses its already checked whole theorem before that expression expands. No
normalization or unification rule was added to fix the proof.

## Precise remaining boundary

Specializing H to the identity gives a defined whole functor
`nerve_left_curry_right_view_func(I,B,C)`. This is a new right-closure view
to compare with the original walking-left-curry functor. It does not replace
the existing geometric encoder or decoder.

The following remain required:

- identify this universal view with the original whole curry map;
- establish the parameter compatibility identifying the family-level
  uncurry composite with composition by the original whole uncurry map;
- establish the other whole map composite and its higher computation;
- propagate those results through the fixed-bracketing geometric recursion
  and the common index.

Thus these paths are not yet relabelled as the two whole internal
curry/uncurry inverse laws. No objectwise functor extensionality is used.
If the map comparison needs another core compatibility, identify its actual
owner and profile before adding a law; do not silently assume the desired
geometric inverse or replace its actual maps.

## Qualification

| Scope | Outcome | Time | Peak receipt RSS | Receipt |
| --- | --- | --- | --- | --- |
| Inline exchange staging, 81 inputs | Failed at the first shape comparison | 264.204s | See receipt | `20261106T231150Z-04b5fa18d1ef4fac86bea8ebaf8caed5` |
| Staged family proof, 81 inputs | Passed | 226.076s | 1,204,420 KiB | `20261106T231948Z-55be3954cd144815bbe7f45d54377e31` |
| Coupled cube/mixed scope, 87 inputs | Passed | 220.611s | 1,202,116 KiB | `20261106T232508Z-94154e39dad94cc98cba45d87a979bb8` |

All runs use subject reduction, warnings, serial execution, 450s/2GiB,
64MiB per file, no swap and `OCAMLRUNPARAM=o=20,v=1024`. No default or
memory limit changed. The two passing scopes retain the previous mixed
warning-family and term-head inventories: 2,601 critical pairs and 181
replaceable patterns, with no parser issue. These inherited warnings remain
qualification obligations; their unchanged count is not a confluence proof.
The wrong-parameter-diagram negative passes and the independent pre-eta Ω
normal form remains intact. The copied core is unchanged.

The replay supports an explicitly named extension parent, so the closure
modes reuse the exact mixed construction without duplicating its assembly.
An assembled replay verifies the previous 81-input mixed-integration snapshot
unchanged. The new source contains no primitive, rewrite or unification clause.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode closure-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode closure-integration
```

The new extension inherits the exact mixed candidate, adds four existing
right-closure/profile proof modules and the new family proof. The original
cube and mixed modes retain their previous inputs. `closure-inline-pending`
preserves the failed inline proof as an explicit diagnostic mode.
