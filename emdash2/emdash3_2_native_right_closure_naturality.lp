/*
  Native nerve construction and laws.
  Audited source: native_right_closure_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_tensor_left_action;

// Fixed target map on the explicit conventional-lax profile.
symbol nerve_profile_postcompose [B C D : Cat] (H : τ (Functor C D))
  : τ (Functor (GrayHom_lax B C) (GrayHom_lax B D))
≔ @comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B D)
    (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C D H)
      (@grayhom_lax_include_func B C));

// Ordinary view of whole right curry; the profile conversion is explicit.
symbol nerve_right_curry_view (A B C : Cat)
  : τ (Functor (Functor_cat (GrayTensor_R A B) C)
      (Functor_cat A (GrayHom_lax B C)))
≔ @comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func A (GrayHom_lax B C))
    (@comp_cat_fapp0 _ _ _ (gray_curry_R_func A B C)
      (nerve_lax_profile_admit_func (GrayTensor_R A B) C));

// Structural target naturality of the selected canonical right closure.
// This extends the fixed-parameter beta/eta contract; it is not derived from
// the earlier point projections. No operational map accepts this path.
constant symbol nerve_right_curry_target_naturality [A B C D : Cat]
  (H : τ (Functor C D))
  : τ (@= (Functor (Functor_cat (GrayTensor_R A B) C)
                    (Functor_cat A (GrayHom_lax B D)))
      (@comp_cat_fapp0 _ _ _ (nerve_right_curry_view A B D)
        (@comp_cat_cov_func (GrayTensor_R A B) C D H))
      (@comp_cat_fapp0 _ _ _
        (@comp_cat_cov_func A (GrayHom_lax B C) (GrayHom_lax B D)
          (@nerve_profile_postcompose B C D H))
        (nerve_right_curry_view A B C)));
