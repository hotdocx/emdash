/*
  Native nerve construction and laws.
  Audited source: native_augmented_simplex_faces.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_simplex_levels;

symbol native_geometric_empty_restriction (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat native_empty_shape C))
≔ @oplax_precomp_func native_empty_shape (native_join_simplex_shape n) C
    (native_empty_func (native_join_simplex_shape n));

symbol NativeAugmentedFaceMap (C : Cat) (p n : τ Nat_grpd) : Grpd
≔ Function_grpd (FaceCode p n) (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p));

symbol native_augmented_simplex_face_func (C : Cat) (p n : τ Nat_grpd)
 : τ (NativeAugmentedFaceMap C p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedFaceMap C p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, NativeAugmentedFaceMap C zero n)
        (λ _ : τ (FaceCode zero zero), @id_func (Terminal_cat))
        (λ k : τ Nat_grpd, λ _ : τ (NativeAugmentedFaceMap C zero k),
          λ _ : τ (FaceCode zero (succ k)), Terminal_func (native_simplex_cat C k)) n)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedFaceMap C h n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, NativeAugmentedFaceMap C (succ h) n)
          (λ f : τ (FaceCode (succ h) zero),
            @raw_simplex_nonempty_zero_elim h (@face_code_raw (succ h) zero f)
              (Functor (Terminal_cat) (native_augmented_simplex_cat C (succ h))))
          (λ k : τ Nat_grpd, λ _ : τ (NativeAugmentedFaceMap C (succ h) k),
            λ f : τ (FaceCode (succ h) (succ k)), @native_simplex_face_func C h k f) n) p n;

symbol GeometricAugmentedFaceMap (C : Cat) (p n : τ Nat_grpd) : Grpd
≔ Function_grpd (FaceCode p n) (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p));

symbol geometric_augmented_simplex_face_func (C : Cat) (p n : τ Nat_grpd)
 : τ (GeometricAugmentedFaceMap C p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedFaceMap C p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, GeometricAugmentedFaceMap C zero n)
        (λ _ : τ (FaceCode zero zero), @id_func (Functor_oplax_cat native_empty_shape C))
        (λ k : τ Nat_grpd, λ _ : τ (GeometricAugmentedFaceMap C zero k),
          λ _ : τ (FaceCode zero (succ k)), native_geometric_empty_restriction C k) n)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedFaceMap C h n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, GeometricAugmentedFaceMap C (succ h) n)
          (λ f : τ (FaceCode (succ h) zero),
            @raw_simplex_nonempty_zero_elim h (@face_code_raw (succ h) zero f)
              (Functor (Functor_oplax_cat native_empty_shape C) (geometric_augmented_simplex_cat C (succ h))))
          (λ k : τ Nat_grpd, λ _ : τ (GeometricAugmentedFaceMap C (succ h) k),
            λ f : τ (FaceCode (succ h) (succ k)), @geometric_simplex_face_func C h k f) n) p n;
