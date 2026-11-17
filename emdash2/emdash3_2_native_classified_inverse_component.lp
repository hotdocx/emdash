/*
  Native nerve construction and laws.
  Audited source: native_classified_inverse_component.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_coefficient_reference_square;

symbol native_classified_inverse_component_path [K L : Cat]
 [F G : τ (Functor K L)] (U : τ (@StrictTransfor K L F G))
 (u : τ (@StrictTransfPointwiseOmegaAlong K L F G (@strict_transfor K L F G U)))
 (x : τ (Obj K))
 : τ (@= (Hom L (fapp0 G x) (fapp0 F x))
    (@tapp0_fapp0 K L G F x
      (@strict_transfor K L G F (@pointwise_cart_left_inverse K L F G U u)))
    (@omega_equiv_along_left_inv L (fapp0 F x) (fapp0 G x)
      (@tapp0_fapp0 K L F G x (@strict_transfor K L F G U)) (u x)))
≔ @eq_ap (@Transf K L G F) (Hom L (fapp0 G x) (fapp0 F x))
    (λ V, @tapp0_fapp0 K L G F x V) _ _
    (@make_strict_transfor_carrier_path K L G F
      (@strict_transf_pointwise_left_inverse K L F G (@strict_transfor K L F G U) u)
      (@strict_inverse_is_strict K L F G U u));
