/*
  Native nerve construction and laws.
  Audited source: native_augmented_coefficient_faces.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_level_coefficients;

symbol NativeAugmentedCoefficientFace (p n : τ Nat_grpd) : Grpd
≔ Function_grpd (FaceCode p n)
    (Hom NativeSimplexCoefficientCat (native_augmented_level_coeff n) (native_augmented_level_coeff p));

symbol native_augmented_face_coeff (p n : τ Nat_grpd) : τ (NativeAugmentedCoefficientFace p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedCoefficientFace p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, NativeAugmentedCoefficientFace zero n)
        (λ _ : τ (FaceCode zero zero), @id NativeSimplexCoefficientCat (native_augmented_level_coeff zero))
        (λ k : τ Nat_grpd, λ _ : τ (NativeAugmentedCoefficientFace zero k),
          λ _ : τ (FaceCode zero (succ k)), @Terminal_cart_funcd Cat_cart (native_simplex_coeff k)) n)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedCoefficientFace h n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, NativeAugmentedCoefficientFace (succ h) n)
          (λ f : τ (FaceCode (succ h) zero), @raw_simplex_nonempty_zero_elim h
            (@face_code_raw (succ h) zero f)
            (Hom NativeSimplexCoefficientCat (native_augmented_level_coeff zero) (native_augmented_level_coeff (succ h))))
          (λ k : τ Nat_grpd, λ _ : τ (NativeAugmentedCoefficientFace (succ h) k),
            λ f : τ (FaceCode (succ h) (succ k)), @native_simplex_face_coeff h k f) n) p n;

symbol GeometricAugmentedCoefficientFace (p n : τ Nat_grpd) : Grpd
≔ Function_grpd (FaceCode p n)
    (Hom NativeSimplexCoefficientCat (geometric_augmented_level_coeff n) (geometric_augmented_level_coeff p));

symbol geometric_augmented_face_coeff (p n : τ Nat_grpd) : τ (GeometricAugmentedCoefficientFace p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedCoefficientFace p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, GeometricAugmentedCoefficientFace zero n)
        (λ _ : τ (FaceCode zero zero), @id NativeSimplexCoefficientCat (geometric_augmented_level_coeff zero))
        (λ k : τ Nat_grpd, λ _ : τ (GeometricAugmentedCoefficientFace zero k),
          λ _ : τ (FaceCode zero (succ k)), @native_oplax_shape_reindex native_empty_shape (native_join_simplex_shape k) (native_empty_func (native_join_simplex_shape k))) n)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedCoefficientFace h n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, GeometricAugmentedCoefficientFace (succ h) n)
          (λ f : τ (FaceCode (succ h) zero), @raw_simplex_nonempty_zero_elim h
            (@face_code_raw (succ h) zero f)
            (Hom NativeSimplexCoefficientCat (geometric_augmented_level_coeff zero) (geometric_augmented_level_coeff (succ h))))
          (λ k : τ Nat_grpd, λ _ : τ (GeometricAugmentedCoefficientFace (succ h) k),
            λ f : τ (FaceCode (succ h) (succ k)), @native_oplax_shape_reindex (native_join_simplex_shape h) (native_join_simplex_shape k) (@geometric_simplex_face_shape h k f)) n) p n;
