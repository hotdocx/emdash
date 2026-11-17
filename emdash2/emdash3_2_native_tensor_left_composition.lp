/*
  Native nerve construction and laws.
  Audited source: native_tensor_left_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_right_closure_naturality;

// Object projection of the whole structural square, before raw composition.
symbol nerve_right_curry_target_projected [A B C D : Cat]
  (H : τ (Functor C D)) (J : τ (Functor (GrayTensor_R A B) C))
  : τ (@= (Functor A (GrayHom_lax B D))
      (fapp0 (nerve_right_curry_view A B D)
        (fapp0 (@comp_cat_cov_func (GrayTensor_R A B) C D H) J))
      (fapp0 (@comp_cat_cov_func A (GrayHom_lax B C) (GrayHom_lax B D)
          (@nerve_profile_postcompose B C D H))
        (fapp0 (nerve_right_curry_view A B C) J)))
≔ @eq_ap (Functor (Functor_cat (GrayTensor_R A B) C) (Functor_cat A (GrayHom_lax B D)))
    (Functor A (GrayHom_lax B D))
    (λ Q : τ (Functor (Functor_cat (GrayTensor_R A B) C) (Functor_cat A (GrayHom_lax B D))), fapp0 Q J)
    _ _ (@nerve_right_curry_target_naturality A B C D H);

// Read the same square at an entire strict tensor diagram J.
symbol nerve_right_curry_target_at [A B C D : Cat]
  (H : τ (Functor C D)) (J : τ (Functor (GrayTensor_R A B) C))
  : τ (@= (Functor A (GrayHom_lax B D))
      (@gray_curry_R A B D (@comp_cat_fapp0 (GrayTensor_R A B) C D H J))
      (@comp_cat_fapp0 A (GrayHom_lax B C) (GrayHom_lax B D)
        (@nerve_profile_postcompose B C D H) (@gray_curry_R A B C J)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (GrayTensor_R A B) D) (Functor A (GrayHom_lax B D))
      (λ U : τ (Functor (GrayTensor_R A B) D), @gray_curry_R A B D U)
      _ _ (@eq_sym _ _ _ (@nerve_postcomposition_value_path (GrayTensor_R A B) C D H J)))
    (@eq_trans _ _ _ _ (@nerve_right_curry_target_projected A B C D H J)
      (@nerve_postcomposition_value_path A (GrayHom_lax B C) (GrayHom_lax B D)
        (@nerve_profile_postcompose B C D H) (@gray_curry_R A B C J)));

// Coevaluation naturality is a consequence, by the actual tensor identity.
symbol nerve_right_coevaluation_target [A B C : Cat]
  (H : τ (Functor (GrayTensor_R A B) C))
  : τ (@= (Functor A (GrayHom_lax B C))
      (@gray_curry_R A B C H)
      (@comp_cat_fapp0 A (GrayHom_lax B (GrayTensor_R A B)) (GrayHom_lax B C)
        (@nerve_profile_postcompose B (GrayTensor_R A B) C H) (gray_coevaluation_R_func A B)))
≔ @nerve_right_curry_target_at A B (GrayTensor_R A B) C H (@id_func (GrayTensor_R A B));

// Proof reflection through the actual right-closure inverse operations.
// The equality input is proof-only, not an operational parameter.
symbol nerve_right_curry_reflect [A B C : Cat]
  (H J : τ (Functor (GrayTensor_R A B) C))
  (p : τ (@= (Functor A (GrayHom_lax B C)) (@gray_curry_R A B C H) (@gray_curry_R A B C J)))
  : τ (@= (Functor (GrayTensor_R A B) C) H J)
≔ @eq_trans _ _ _ _ (@eq_sym _ _ _ (@gray_uncurry_curry_R_at A B C H))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor A (GrayHom_lax B C)) (Functor (GrayTensor_R A B) C)
        (λ U : τ (Functor A (GrayHom_lax B C)), @gray_uncurry_R A B C U) _ _ p)
      (@gray_uncurry_curry_R_at A B C J));
