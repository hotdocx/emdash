/*
  Native nerve construction and laws.
  Audited source: native_tensor_left_action.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_reverse_closure_objects;

// Stage the existing represented/raw composition comparison before uncurry.
symbol nerve_postcomposition_value_path [X Y Z : Cat]
  (F : τ (Functor Y Z)) (D : τ (Functor X Y))
  : τ (@= (Functor X Z)
      (@fapp0 (Functor_cat X Y) (Functor_cat X Z) (@comp_cat_cov_func X Y Z F) D)
      (@comp_cat_fapp0 X Y Z F D))
≔ @eq_refl (Functor X Z) (@comp_cat_fapp0 X Y Z F D);
