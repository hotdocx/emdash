/*
  Native nerve construction and laws.
  Audited source: native_tensor_right_identity.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_face_words;
require open emdash.emdash3_2_native_cube_word_reversal_coherence;
require open emdash.emdash3_2_native_profile_restore;

symbol native_tensor_right_identity (A B : Cat)
 : τ (@= (Functor (GrayTensor_R A B) (GrayTensor_R A B))
    (@nerve_tensor_right_map A B B (@id_func B)) (@id_func (GrayTensor_R A B)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor A (GrayHom_lax B (GrayTensor_R A B)))
      (Functor (GrayTensor_R A B) (GrayTensor_R A B))
      (λ H, @gray_uncurry_R A B (GrayTensor_R A B) H)
      _ _ (@eq_ap (Functor (GrayHom_lax B (GrayTensor_R A B)) (GrayHom_lax B (GrayTensor_R A B)))
        (Functor A (GrayHom_lax B (GrayTensor_R A B)))
        (λ H, @comp_cat_fapp0 _ _ _ H (gray_coevaluation_R_func A B))
        _ _ (nerve_profile_restore_path B (GrayTensor_R A B))))
    (@gray_uncurry_curry_R_at A B (GrayTensor_R A B) (@id_func (GrayTensor_R A B)));
