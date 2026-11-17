/*
  Native nerve construction and laws.
  Audited source: native_simplex_drop_first.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_recursive_simplex_observations;

symbol native_simplex_drop_apex_family (H : τ (Functor Cat_cart Cat_cart)) (C : Cat)
 : τ (@StrictTransfor (Op_cat C) Cat_cart
    (native_simplex_step_family H C) (@Const_catd (Op_cat C) (fapp0 H C)))
≔ @fapp1_fapp0 _ _ (@comp_cat_cov_cart_func (Op_cat C) Cat_cart Cat_cart H)
    (@PathOut_cat_func C) (@Const_catd (Op_cat C) C)
    (@sigma_proj1_family_funcd (Op_cat C) C (@hom_int C C (@id_func C)));

symbol native_simplex_drop_apex (H : τ (Functor Cat_cart Cat_cart)) (C : Cat)
 : τ (Functor (native_simplex_step_cat H C) (fapp0 H C))
≔ @TotalOp_func
    (@Sigma_cat (TotalOp_cat C) (@TotalOp_catd (Op_cat C) (native_simplex_step_family H C)))
    (TotalOp_cat (fapp0 H C))
    (@comp_cat_fapp0 _ _ _
      (@Product_projR_func (TotalOp_cat C) (TotalOp_cat (fapp0 H C)))
      (@sigma_map_func (TotalOp_cat C) (@TotalOp_catd (Op_cat C) (native_simplex_step_family H C))
        (@Const_catd (TotalOp_cat C) (TotalOp_cat (fapp0 H C)))
        (@strict_transfor _ _ _ _
          (@TotalOp_funcd (Op_cat C) (native_simplex_step_family H C)
            (@Const_catd (Op_cat C) (fapp0 H C)) (native_simplex_drop_apex_family H C)))));
