/*
  Native nerve construction and laws.
  Audited source: native_augmented_encoder_coefficient.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_empty_comparison_coefficient;

symbol native_unaugmented_encoder_component_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape n) C))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
      (@strict_transfor _ _ _ _ (native_join_simplex_encoder_coeff n))) (native_join_simplex_encode C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, @= (Functor (native_simplex_cat C k) (Functor_oplax_cat (native_join_simplex_shape k) C))
      (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
        (@strict_transfor _ _ _ _ (native_join_simplex_encoder_coeff k))) (native_join_simplex_encode C k))
    (@eq_refl _ _) (λ k : τ Nat_grpd, λ _, @eq_refl _ _) n;

symbol native_augmented_encoder_coefficient (m : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_augmented_level_coeff m) (geometric_augmented_level_coeff m))
≔ @nat_elim
    (λ m : τ Nat_grpd, @StrictTransfor Cat_cart Cat_cart
      (native_augmented_level_coeff m) (geometric_augmented_level_coeff m))
    native_empty_encode_coefficient
    (λ n : τ Nat_grpd, λ _, native_join_simplex_encoder_coeff n) m;

symbol native_augmented_encoder_component_path (C : Cat) (m : τ Nat_grpd)
 : τ (@= (Functor (native_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
      (@strict_transfor _ _ _ _ (native_augmented_encoder_coefficient m))) (native_augmented_simplex_encode C m))
≔ @nat_elim
    (λ m : τ Nat_grpd, @= (Functor (native_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m))
      (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
        (@strict_transfor _ _ _ _ (native_augmented_encoder_coefficient m))) (native_augmented_simplex_encode C m))
    (native_empty_encoder_component_path C)
    (λ n : τ Nat_grpd, λ _, native_unaugmented_encoder_component_path C n) m;
