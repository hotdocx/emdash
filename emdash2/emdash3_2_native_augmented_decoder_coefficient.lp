/*
  Native nerve construction and laws.
  Audited source: native_augmented_decoder_coefficient.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cart_inverse_component_data;
require open emdash.emdash3_2_native_augmented_encoder_coefficient;

symbol native_augmented_encoder_inverse_data (m : τ Nat_grpd)
 : τ (@StrictTransfPointwiseOmegaAlong Cat_cart Cat_cart
    (native_augmented_level_coeff m) (geometric_augmented_level_coeff m)
    (@strict_transfor _ _ _ _ (native_augmented_encoder_coefficient m)))
≔ λ C : Cat,
    @native_cart_inverse_component_data (native_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m)
      (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
        (@strict_transfor _ _ _ _ (native_augmented_encoder_coefficient m)))
      (native_augmented_simplex_encode C m) (native_augmented_simplex_decode C m)
      (native_augmented_encoder_component_path C m)
      (sigma_Fst (native_augmented_simplex_laws C m)) (sigma_Snd (native_augmented_simplex_laws C m));

symbol native_augmented_decoder_coefficient (m : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (geometric_augmented_level_coeff m) (native_augmented_level_coeff m))
≔ @pointwise_cart_left_inverse Cat_cart Cat_cart
    (native_augmented_level_coeff m) (geometric_augmented_level_coeff m)
    (native_augmented_encoder_coefficient m) (native_augmented_encoder_inverse_data m);
