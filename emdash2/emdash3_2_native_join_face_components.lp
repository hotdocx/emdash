/*
  Native nerve construction and laws.
  Audited source: native_join_face_components.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_words;
require open emdash.emdash3_2_native_positive_join_first_face_component;

symbol native_join_coefficient_square_component [S P : Cat] (j : τ (Functor S P))
 (H J : τ (Functor Cat_cart Cat_cart))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff P)))
 (V : τ (@StrictTransfor Cat_cart Cat_cart J (native_oplax_diagram_coeff S)))
 (W : τ (@StrictTransfor Cat_cart Cat_cart H J))
 (square : τ (@= (Hom NativeSimplexCoefficientCat H (native_oplax_diagram_coeff S))
    (@comp_fapp0 NativeSimplexCoefficientCat H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
      (@native_oplax_shape_reindex S P j) U)
    (@comp_fapp0 NativeSimplexCoefficientCat H J (native_oplax_diagram_coeff S) V W))) (C : Cat)
 : τ (@= (Functor (fapp0 H C) (Functor_oplax_cat S C))
    (@comp_cat_fapp0 (fapp0 H C) (Functor_oplax_cat P C) (Functor_oplax_cat S C)
      (@oplax_precomp_func S P C j)
      (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
        H (native_oplax_diagram_coeff P) U))
    (@comp_cat_fapp0 (fapp0 H C) (fapp0 J C) (Functor_oplax_cat S C)
      (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
        J (native_oplax_diagram_coeff S) V)
      (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C) H J W)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_coefficient_restriction_component_path S P H j U C))
    (@eq_trans _ _ _ _
      (@eq_ap (Hom NativeSimplexCoefficientCat H (native_oplax_diagram_coeff S))
        (Functor (fapp0 H C) (Functor_oplax_cat S C))
        (λ T, @fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
          H (native_oplax_diagram_coeff S) T) _ _ square)
      (@functor_composition_path NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
        H J (native_oplax_diagram_coeff S) V W));

symbol native_join_face_encode_path [C : Cat] [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (@= (Functor (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape p) C))
    (@comp_cat_fapp0 (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape p) C)
      (@geometric_simplex_face_func C p n f) (native_join_simplex_encode C n))
    (@comp_cat_fapp0 (native_simplex_cat C n) (native_simplex_cat C p)
      (Functor_oplax_cat (native_join_simplex_shape p) C)
      (native_join_simplex_encode C p) (@native_simplex_face_func C p n f)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_join_postcompose_comparison Cat_cat (native_simplex_cat C n)
      (Functor_oplax_cat (native_join_simplex_shape n) C) (Functor_oplax_cat (native_join_simplex_shape p) C)
      (@geometric_simplex_face_func C p n f) _ _ (native_join_encoder_coefficient_component_path C n)))
    (@eq_trans _ _ _ _
      (@native_join_coefficient_square_component (native_join_simplex_shape p) (native_join_simplex_shape n)
        (@geometric_simplex_face_shape p n f) (native_simplex_coeff n) (native_simplex_coeff p)
        (native_join_simplex_encoder_coeff n) (native_join_simplex_encoder_coeff p)
        (@native_simplex_face_coeff p n f) (@native_join_face_comparison p n f) C)
      (@native_join_precompose_comparison Cat_cat (native_simplex_cat C n) (native_simplex_cat C p)
        (Functor_oplax_cat (native_join_simplex_shape p) C) (@native_simplex_face_func C p n f)
        _ _ (native_join_encoder_coefficient_component_path C p)));
