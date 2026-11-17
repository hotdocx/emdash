/*
  Native nerve construction and laws.
  Audited source: native_left_coevaluation_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_composition_controls;
require open emdash.emdash3_2_native_shape_reindex_derived;

// Derive the other target-profile equation by whole exchange reflection.
symbol native_shape_lax_target_path [K I A B : Cat]
 (D : τ (Functor K (Functor_cat I A))) (F : τ (Functor A B))
 : τ (@= (Functor I (Functor_oplax_cat K B))
    (@comp_cat_fapp0 _ _ _ (@native_oplax_postcomp_func K A B F)
      (@diagram_family_shape_func K I A D))
    (@diagram_family_shape_func K I B
      (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func I A B F) D)))
≔ @native_shape_reflect_oplax I K B
    (@comp_cat_fapp0 _ _ _ (@native_oplax_postcomp_func K A B F)
      (@diagram_family_shape_func K I A D))
    (@diagram_family_shape_func K I B
      (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func I A B F) D))
    (@eq_trans _ _ _ _
      (@eq_sym _ _ _ (@native_exchange_target_raw_path I K A B
        (@diagram_family_shape_func K I A D) F))
      (@eq_trans _ _ _ _
        (@eq_ap (Functor K (Functor_cat I A)) (Functor K (Functor_cat I B))
          (λ H, @comp_cat_fapp0 _ _ _ (@comp_cat_cov_func I A B F) H)
          _ _ (@native_family_double_lax K I A D))
        (@eq_sym _ _ _ (@native_family_double_lax K I B
          (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func I A B F) D)))));

// Forget only the profile presentation in the already proved coevaluation square.
symbol native_tensor_coevaluation_underlying_path [A B D : Cat] (F : τ (Functor B D))
 : τ (@= (Functor A (Functor_cat B (GrayTensor_R A D)))
    (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B (GrayTensor_R A B) (GrayTensor_R A D)
      (@nerve_tensor_right_map A B D F))
      (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func B (GrayTensor_R A B)) (gray_coevaluation_R_func A B)))
    (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D (GrayTensor_R A D) F)
      (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func D (GrayTensor_R A D)) (gray_coevaluation_R_func A D))))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _
      (@native_profile_cancel_middle A (Functor_cat B (GrayTensor_R A D)) B (GrayTensor_R A D)
        (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B (GrayTensor_R A B) (GrayTensor_R A D)
          (@nerve_tensor_right_map A B D F))
          (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func B (GrayTensor_R A B)) (gray_coevaluation_R_func A B)))
        (@id_func (Functor_cat B (GrayTensor_R A D)))))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor A (GrayHom_lax B (GrayTensor_R A D)))
        (Functor A (Functor_cat B (GrayTensor_R A D)))
        (λ H, @comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func B (GrayTensor_R A D)) H)
        _ _ (@native_tensor_right_coevaluation_path A B D F))
      (@native_profile_cancel_middle A (Functor_cat B (GrayTensor_R A D)) B (GrayTensor_R A D)
        (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D (GrayTensor_R A D) F)
          (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func D (GrayTensor_R A D)) (gray_coevaluation_R_func A D)))
        (@id_func (Functor_cat B (GrayTensor_R A D)))));

symbol native_left_coevaluation_naturality [A B D : Cat] (F : τ (Functor B D))
 : τ (@= (Functor B (Functor_oplax_cat A (GrayTensor_R A D)))
    (@comp_cat_fapp0 _ _ _ (@native_oplax_postcomp_func A (GrayTensor_R A B) (GrayTensor_R A D)
      (@nerve_tensor_right_map A B D F)) (nerve_left_coevaluation_func A B))
    (@comp_cat_fapp0 _ _ _ (nerve_left_coevaluation_func A D) F))
≔ @eq_trans _ _ _ _
    (@native_shape_lax_target_path A B (GrayTensor_R A B) (GrayTensor_R A D)
      (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func B (GrayTensor_R A B)) (gray_coevaluation_R_func A B))
      (@nerve_tensor_right_map A B D F))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor A (Functor_cat B (GrayTensor_R A D)))
        (Functor B (Functor_oplax_cat A (GrayTensor_R A D)))
        (λ H, @diagram_family_shape_func A B (GrayTensor_R A D) H)
        _ _ (@native_tensor_coevaluation_underlying_path A B D F))
      (@eq_sym _ _ _ (@native_shape_lax_index_path A B D (GrayTensor_R A D)
        (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func D (GrayTensor_R A D)) (gray_coevaluation_R_func A D)) F)));
