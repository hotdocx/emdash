/*
  Native nerve construction and laws.
  Audited source: native_oplax_dual_coefficient.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_coefficient;

symbol native_oplax_dual_target_coeff (S : Cat)
  : τ (Functor (CoAbove2_cat Cat_cart) Cat_cart)
≔ @comp_cat_fapp0 (CoAbove2_cat Cat_cart) Cat_cart Cat_cart
    (native_oplax_diagram_coeff (TotalOp_cat S)) total_op_cart;

injective symbol native_oplax_total_dual_coeff (S : Cat)
  : τ (@StrictTransfor (CoAbove2_cat Cat_cart) Cat_cart
      (@TotalOp_catd Cat_cart (native_oplax_diagram_coeff S))
      (native_oplax_dual_target_coeff S));

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ (native_oplax_total_dual_coeff $S))
  ↪ native_oplax_total_dual $S $C;

symbol native_oplax_total_dual_family [K : Cat] (S : Cat) (E : τ (Catd K))
  : τ (Hom (Functor_cart_cat (CoAbove2_cat K) Cat_cart)
      (@TotalOp_catd K (@comp_cat_fapp0 K Cat_cart Cat_cart (native_oplax_diagram_coeff S) E))
      (@comp_cat_fapp0 (CoAbove2_cat K) Cat_cart Cat_cart
        (native_oplax_diagram_coeff (TotalOp_cat S)) (@TotalOp_catd K E)))
≔ @fapp1_fapp0 _ _
    (@comp_cat_con_cart_func (CoAbove2_cat K) (CoAbove2_cat Cat_cart) Cat_cart
      (@CoAbove2_func K Cat_cart E))
    (@TotalOp_catd Cat_cart (native_oplax_diagram_coeff S))
    (native_oplax_dual_target_coeff S) (native_oplax_total_dual_coeff S);
