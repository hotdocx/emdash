/*
  Native nerve construction and laws.
  Audited source: native_empty_comparison_coefficient.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_classified_inverse_component;

symbol native_empty_decode_coefficient
 : τ (@StrictTransfor Cat_cart Cat_cart (native_oplax_diagram_coeff native_empty_shape)
    (@Const_func Cat_cart Cat_cart Terminal_cat))
≔ @Terminal_cart_funcd Cat_cart (native_oplax_diagram_coeff native_empty_shape);

symbol native_empty_decode_coefficient_inverse_data
 : τ (@StrictTransfPointwiseOmegaAlong Cat_cart Cat_cart
    (native_oplax_diagram_coeff native_empty_shape) (@Const_func Cat_cart Cat_cart Terminal_cat)
    (@strict_transfor _ _ _ _ native_empty_decode_coefficient))
≔ λ C : Cat,
    @omega_equiv_along_intro Cat_cart (Functor_oplax_cat native_empty_shape C) Terminal_cat
      (native_empty_diagram_decode C) (native_empty_diagram_encode C) (native_empty_diagram_encode C)
      (@eq_trans _ _ _ _
        (@native_cart_valued_composition_path Cat_cart (@id_func Cat_cart)
          (Functor_oplax_cat native_empty_shape C) Terminal_cat (Functor_oplax_cat native_empty_shape C)
          (native_empty_diagram_encode C) (native_empty_diagram_decode C))
        (native_empty_diagram_eta C))
      (@eq_trans _ _ _ _
        (@native_cart_valued_composition_path Cat_cart (@id_func Cat_cart)
          Terminal_cat (Functor_oplax_cat native_empty_shape C) Terminal_cat
          (native_empty_diagram_decode C) (native_empty_diagram_encode C))
        (native_empty_diagram_beta C));

symbol native_empty_encode_coefficient
 : τ (@StrictTransfor Cat_cart Cat_cart (@Const_func Cat_cart Cat_cart Terminal_cat)
    (native_oplax_diagram_coeff native_empty_shape))
≔ @pointwise_cart_left_inverse Cat_cart Cat_cart
    (native_oplax_diagram_coeff native_empty_shape) (@Const_func Cat_cart Cat_cart Terminal_cat)
    native_empty_decode_coefficient native_empty_decode_coefficient_inverse_data;

symbol native_empty_encoder_component_path (C : Cat)
 : τ (@= (Functor Terminal_cat (Functor_oplax_cat native_empty_shape C))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
      (@strict_transfor _ _ _ _ native_empty_encode_coefficient)) (native_empty_diagram_encode C))
≔ @native_classified_inverse_component_path Cat_cart Cat_cart
    (native_oplax_diagram_coeff native_empty_shape) (@Const_func Cat_cart Cat_cart Terminal_cat)
    native_empty_decode_coefficient native_empty_decode_coefficient_inverse_data C;
