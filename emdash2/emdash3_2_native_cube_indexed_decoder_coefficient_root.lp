/*
  Native nerve construction and laws.
  Audited source: native_cube_indexed_decoder_coefficient_root.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_indexed_decoder_boundaries;

injective symbol native_cube_indexed_decoder_coefficient_cart
 : τ (@StrictTransfor Cat_cart NativeCubeNerveCartesianFamily_cat
     geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func);

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ native_cube_indexed_decoder_coefficient_cart)
 ↪ native_geometric_decode_cart $C;

rule @tapp1_func _ _ _ _ $A $B
    (@strict_transfor _ _ _ _ native_cube_indexed_decoder_coefficient_cart)
 ↪ native_cube_indexed_decoder_left_hom $A $B;

// Preserve the same postcomposition cut as the whole Hom projection.
rule @tapp1_fapp0 _ _ _ _ $A $B
    (@strict_transfor _ _ _ _ native_cube_indexed_decoder_coefficient_cart) $F
 ↪ @hom_postcomp_fapp0 NativeCubeNerveCartesianFamily_cat NativeCubeNerveCartesianFamily_cat
      (@id_func NativeCubeNerveCartesianFamily_cat) (geometric_semicubical_nerve_func $A)
      (geometric_semicubical_nerve_func $B) (semicubical_nerve_func $B)
      (native_geometric_decode_cart $B) (@geometric_cube_nerve_coefficient_map $A $B $F);

symbol native_cube_indexed_decoder_coefficient_transf
 : τ (@Transf Cat_cart NativeCubeNerveCartesianFamily_cat
     geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func)
≔ @strict_transfor _ _ _ _ native_cube_indexed_decoder_coefficient_cart;
