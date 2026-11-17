/*
  Native nerve construction and laws.
  Audited source: native_tensor_axis_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_word_identity;
require open emdash.emdash3_2;
require open emdash.emdash3_2_native_tensor_right_laws;

// Alias: ordinary fixed evaluation after forgetting the explicit lax profile.
symbol native_profile_evaluation_at [B C : Cat] (b : τ (Obj B))
 : τ (Functor (GrayHom_lax B C) C)
≔ @comp_cat_fapp0 _ _ _ (@fapp0_func B C b) (@grayhom_lax_include_func B C);

symbol native_profile_evaluation_post [B C D : Cat]
 (b : τ (Obj B)) (F : τ (Functor C D))
 : τ (@= (Functor (GrayHom_lax B C) D)
    (@comp_cat_fapp0 _ _ _ (@native_profile_evaluation_at B D b) (@nerve_profile_postcompose B C D F))
    (@comp_cat_fapp0 _ _ _ F (@native_profile_evaluation_at B C b)))
≔ @eq_trans _ _ _ _
    (@native_profile_cancel_middle (GrayHom_lax B C) D B D
      (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C D F) (@grayhom_lax_include_func B C))
      (@fapp0_func B D b))
    (@eq_ap (Functor (Functor_cat B C) D) (Functor (GrayHom_lax B C) D)
      (λ H, @comp_cat_fapp0 _ _ _ H (@grayhom_lax_include_func B C))
      _ _ (@native_evaluation_postcompose_path B C D b F));

symbol native_profile_evaluation_pre [B D C : Cat]
 (b : τ (Obj B)) (F : τ (Functor B D))
 : τ (@= (Functor (GrayHom_lax D C) C)
    (@comp_cat_fapp0 _ _ _ (@native_profile_evaluation_at B C b) (@nerve_profile_precompose B D C F))
    (@native_profile_evaluation_at D C (fapp0 F b)))
≔ @eq_trans _ _ _ _
    (@native_profile_cancel_middle (GrayHom_lax D C) C B C
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D C F) (@grayhom_lax_include_func D C))
      (@fapp0_func B C b))
    (@eq_ap (Functor (Functor_cat D C) C) (Functor (GrayHom_lax D C) C)
      (λ H, @comp_cat_fapp0 _ _ _ H (@grayhom_lax_include_func D C))
      _ _ (@native_evaluation_precompose_path B D C b F));

// The existing coordinate diagram is whole evaluation of the coevaluation.
symbol native_tensor_second_axis_body [A B : Cat] (b : τ (Obj B))
 : τ (@= (Functor A (GrayTensor_R A B))
    (@nerve_left_coordinate_diagram A B b)
    (@comp_cat_fapp0 _ _ _ (@native_profile_evaluation_at B (GrayTensor_R A B) b)
      (gray_coevaluation_R_func A B)))
≔ @eq_refl _ _;

// Target naturality, read at a, retains the entire B-functor.
symbol native_tensor_first_axis_target [A B C : Cat]
 (a : τ (Obj A)) (H : τ (Functor (GrayTensor_R A B) C))
 : τ (@= (Functor B C)
    (@comp_cat_fapp0 _ _ _ H (fapp0 (gray_coevaluation_R_func A B) a))
    (fapp0 (@gray_curry_R A B C H) a))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_postcomposition_value_path B (GrayTensor_R A B) C H
      (fapp0 (gray_coevaluation_R_func A B) a)))
    (@eq_sym _ _ _
      (@eq_ap (Functor A (GrayHom_lax B C)) (Functor B C)
        (λ K, fapp0 K a) _ _ (@nerve_right_coevaluation_target A B C H)));

symbol native_tensor_first_axis_naturality [A B D : Cat]
 (F : τ (Functor B D)) (a : τ (Obj A))
 : τ (@= (Functor B (GrayTensor_R A D))
    (@comp_cat_fapp0 _ _ _ (@nerve_tensor_right_map A B D F)
      (fapp0 (gray_coevaluation_R_func A B) a))
    (@comp_cat_fapp0 _ _ _ (fapp0 (gray_coevaluation_R_func A D) a) F))
≔ @eq_trans _ _ _ _
    (@native_tensor_first_axis_target A B (GrayTensor_R A D) a (@nerve_tensor_right_map A B D F))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor A (GrayHom_lax B (GrayTensor_R A D)))
        (Functor B (GrayTensor_R A D)) (λ K, fapp0 K a)
        _ _ (@nerve_tensor_right_curried A B D F))
      (@eq_refl _ _));

symbol native_tensor_second_axis_naturality [A B D : Cat]
 (F : τ (Functor B D)) (b : τ (Obj B))
 : τ (@= (Functor A (GrayTensor_R A D))
    (@comp_cat_fapp0 _ _ _ (@nerve_tensor_right_map A B D F) (@nerve_left_coordinate_diagram A B b))
    (@nerve_left_coordinate_diagram A D (fapp0 F b)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor A (GrayTensor_R A B)) (Functor A (GrayTensor_R A D))
      (λ K, @comp_cat_fapp0 _ _ _ (@nerve_tensor_right_map A B D F) K)
      _ _ (@native_tensor_second_axis_body A B b))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor (GrayHom_lax B (GrayTensor_R A B)) (GrayTensor_R A D))
        (Functor A (GrayTensor_R A D))
        (λ K, @comp_cat_fapp0 _ _ _ K (gray_coevaluation_R_func A B))
        _ _ (@eq_sym _ _ _ (@native_profile_evaluation_post B (GrayTensor_R A B) (GrayTensor_R A D)
          b (@nerve_tensor_right_map A B D F))))
      (@eq_trans _ _ _ _
        (@eq_ap (Functor A (GrayHom_lax B (GrayTensor_R A D))) (Functor A (GrayTensor_R A D))
          (λ K, @comp_cat_fapp0 _ _ _ (@native_profile_evaluation_at B (GrayTensor_R A D) b) K)
          _ _ (@native_tensor_right_coevaluation_path A B D F))
        (@eq_trans _ _ _ _
          (@eq_ap (Functor (GrayHom_lax D (GrayTensor_R A D)) (GrayTensor_R A D))
            (Functor A (GrayTensor_R A D))
            (λ K, @comp_cat_fapp0 _ _ _ K (gray_coevaluation_R_func A D))
            _ _ (@native_profile_evaluation_pre B D (GrayTensor_R A D) b F))
          (@eq_sym _ _ _ (@native_tensor_second_axis_body A D (fapp0 F b))))));
