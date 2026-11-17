/*
  Native nerve construction and laws.
  Audited source: native_join_zero_coefficient.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_zero_comparison;
require open emdash.emdash3_2_native_simplex_coefficient_unit_paths;

injective symbol native_join_zero_encoder_cart
 : τ (@StrictTransfor Cat_cart Cat_cart (@id_func Cat_cart)
      (native_oplax_diagram_coeff Terminal_cat));

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ native_join_zero_encoder_cart)
 ↪ native_constant_diagram_exchange Terminal_cat $C;
