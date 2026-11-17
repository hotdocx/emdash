/*
  Native nerve construction and laws.
  Audited source: native_augmented_coefficient_face_components.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_faces;
require open emdash.emdash3_2_native_join_face_restriction;

symbol NativeCoefficientFaceComponent (C : Cat) (p n : τ Nat_grpd) (f : τ (FaceCode p n)) : Grpd
≔ @= (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p))
    (@tapp0_fapp0 Cat_cart Cat_cart (native_augmented_level_coeff n) (native_augmented_level_coeff p) C
      (@strict_transfor _ _ _ _ (native_augmented_face_coeff p n f)))
    (native_augmented_simplex_face_func C p n f);

symbol native_augmented_face_component_path (C : Cat) (p n : τ Nat_grpd)
 : τ (@Pi_grpd (FaceCode p n) (λ f, NativeCoefficientFaceComponent C p n f))
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
      @Pi_grpd (FaceCode p n) (λ f, NativeCoefficientFaceComponent C p n f)))
    (λ n : τ Nat_grpd, λ f : τ (FaceCode zero n),
      @nerve_terminal_valued_path (native_augmented_simplex_cat C n) _ _)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
        @Pi_grpd (FaceCode h n) (λ f, NativeCoefficientFaceComponent C h n f))),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd,
          @Pi_grpd (FaceCode (succ h) n) (λ f, NativeCoefficientFaceComponent C (succ h) n f))
          (λ f : τ (FaceCode (succ h) zero), @raw_simplex_nonempty_zero_elim h
            (@face_code_raw (succ h) zero f) (NativeCoefficientFaceComponent C (succ h) zero f))
          (λ k : τ Nat_grpd,
            λ _ : τ (@Pi_grpd (FaceCode (succ h) k) (λ f, NativeCoefficientFaceComponent C (succ h) k f)),
            λ f : τ (FaceCode (succ h) (succ k)), @eq_refl _ _) n) p n;

symbol GeometricCoefficientFaceComponent (C : Cat) (p n : τ Nat_grpd) (f : τ (FaceCode p n)) : Grpd
≔ @= (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p))
    (@tapp0_fapp0 Cat_cart Cat_cart (geometric_augmented_level_coeff n) (geometric_augmented_level_coeff p) C
      (@strict_transfor _ _ _ _ (geometric_augmented_face_coeff p n f)))
    (geometric_augmented_simplex_face_func C p n f);

symbol geometric_augmented_face_component_path (C : Cat) (p n : τ Nat_grpd)
 : τ (@Pi_grpd (FaceCode p n) (λ f, GeometricCoefficientFaceComponent C p n f))
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
      @Pi_grpd (FaceCode p n) (λ f, GeometricCoefficientFaceComponent C p n f)))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd,
        @Pi_grpd (FaceCode zero n) (λ f, GeometricCoefficientFaceComponent C zero n f))
        (λ f : τ (FaceCode zero zero), @eq_refl _ _)
        (λ k : τ Nat_grpd,
          λ _ : τ (@Pi_grpd (FaceCode zero k) (λ f, GeometricCoefficientFaceComponent C zero k f)),
          λ f : τ (FaceCode zero (succ k)), @native_oplax_shape_component_whole_path native_empty_shape (native_join_simplex_shape k) C (native_empty_func (native_join_simplex_shape k))) n)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
        @Pi_grpd (FaceCode h n) (λ f, GeometricCoefficientFaceComponent C h n f))),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd,
          @Pi_grpd (FaceCode (succ h) n) (λ f, GeometricCoefficientFaceComponent C (succ h) n f))
          (λ f : τ (FaceCode (succ h) zero), @raw_simplex_nonempty_zero_elim h
            (@face_code_raw (succ h) zero f) (GeometricCoefficientFaceComponent C (succ h) zero f))
          (λ k : τ Nat_grpd,
            λ _ : τ (@Pi_grpd (FaceCode (succ h) k) (λ f, GeometricCoefficientFaceComponent C (succ h) k f)),
            λ f : τ (FaceCode (succ h) (succ k)), @native_oplax_shape_component_whole_path (native_join_simplex_shape h) (native_join_simplex_shape k) C (@geometric_simplex_face_shape h k f)) n) p n;
