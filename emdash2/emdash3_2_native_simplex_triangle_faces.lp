/*
  Native nerve construction and laws.
  Audited source: native_simplex_triangle_faces.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_arrow_coefficient;

injective symbol nerve_native_arrow_source_coeff
  : τ (@StrictTransfor Cat_cart Cat_cart nerve_native_arrow_coeff (@id_func Cat_cart));

injective symbol nerve_native_arrow_target_coeff
  : τ (@StrictTransfor Cat_cart Cat_cart nerve_native_arrow_coeff (@id_func Cat_cart));

rule @tapp0_fapp0 _ _ _ _ $C (@strict_transfor _ _ _ _ nerve_native_arrow_source_coeff)
  ↪ cubical_src_func $C;

rule @tapp0_fapp0 _ _ _ _ $C (@strict_transfor _ _ _ _ nerve_native_arrow_target_coeff)
  ↪ cubical_tgt_func $C;
