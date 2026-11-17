/*
  Native nerve construction and laws.
  Audited source: native_tensor_right_laws.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_tensor_profile_laws;

// Source naturality is derived using target naturality and fixed pre/post.
symbol native_right_curry_second_source [A B D C : Cat]
 (F : τ (Functor B D)) (H : τ (Functor (GrayTensor_R A D) C))
 : τ (@= (Functor A (GrayHom_lax B C))
    (@gray_curry_R A B C (@comp_cat_fapp0 _ _ _ H (@nerve_tensor_right_map A B D F)))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D C F) (@gray_curry_R A D C H)))
≔ @eq_trans _ _ _ _
    (@nerve_right_curry_target_at A B (GrayTensor_R A D) C H (@nerve_tensor_right_map A B D F))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor A (GrayHom_lax B (GrayTensor_R A D)))
        (Functor A (GrayHom_lax B C))
        (λ K, @comp_cat_fapp0 _ _ _ (@nerve_profile_postcompose B (GrayTensor_R A D) C H) K)
        _ _ (@nerve_tensor_right_curried A B D F))
      (@eq_trans _ _ _ _
        (@eq_ap (Functor (GrayHom_lax D (GrayTensor_R A D)) (GrayHom_lax B C))
          (Functor A (GrayHom_lax B C))
          (λ K, @comp_cat_fapp0 _ _ _ K (gray_coevaluation_R_func A D))
          _ _ (@native_profile_prepost B D (GrayTensor_R A D) C F H))
        (@eq_ap (Functor A (GrayHom_lax D C)) (Functor A (GrayHom_lax B C))
          (λ K, @comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D C F) K)
          _ _ (@eq_sym _ _ _ (@nerve_right_coevaluation_target A D C H)))));

symbol native_tensor_right_composition [A B D E : Cat]
 (F : τ (Functor B D)) (G : τ (Functor D E))
 : τ (@= (Functor (GrayTensor_R A B) (GrayTensor_R A E))
    (@comp_cat_fapp0 _ _ _ (@nerve_tensor_right_map A D E G) (@nerve_tensor_right_map A B D F))
    (@nerve_tensor_right_map A B E (@comp_cat_fapp0 _ _ _ G F)))
≔ @nerve_right_curry_reflect A B (GrayTensor_R A E)
    (@comp_cat_fapp0 _ _ _ (@nerve_tensor_right_map A D E G) (@nerve_tensor_right_map A B D F))
    (@nerve_tensor_right_map A B E (@comp_cat_fapp0 _ _ _ G F))
    (@eq_trans _ _ _ _
      (@native_right_curry_second_source A B D (GrayTensor_R A E) F (@nerve_tensor_right_map A D E G))
      (@eq_trans _ _ _ _
        (@eq_ap (Functor A (GrayHom_lax D (GrayTensor_R A E)))
          (Functor A (GrayHom_lax B (GrayTensor_R A E)))
          (λ K, @comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D (GrayTensor_R A E) F) K)
          _ _ (@nerve_tensor_right_curried A D E G))
        (@eq_trans _ _ _ _
          (@eq_ap (Functor (GrayHom_lax E (GrayTensor_R A E)) (GrayHom_lax B (GrayTensor_R A E)))
            (Functor A (GrayHom_lax B (GrayTensor_R A E)))
            (λ K, @comp_cat_fapp0 _ _ _ K (gray_coevaluation_R_func A E))
            _ _ (@native_profile_precompose_comp B D E (GrayTensor_R A E) F G))
          (@eq_sym _ _ _ (@nerve_tensor_right_curried A B E (@comp_cat_fapp0 _ _ _ G F))))));

// Whole coevaluation square, for the actual constructed right tensor map.
symbol native_tensor_right_coevaluation_path [A B D : Cat] (F : τ (Functor B D))
 : τ (@= (Functor A (GrayHom_lax B (GrayTensor_R A D)))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_postcompose B (GrayTensor_R A B) (GrayTensor_R A D)
      (@nerve_tensor_right_map A B D F)) (gray_coevaluation_R_func A B))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D (GrayTensor_R A D) F)
      (gray_coevaluation_R_func A D)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_right_coevaluation_target A B (GrayTensor_R A D)
      (@nerve_tensor_right_map A B D F)))
    (@nerve_tensor_right_curried A B D F);
