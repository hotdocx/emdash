/*
  Native nerve construction and laws.
  Audited source: native_indexed_decoder_coefficient_root.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_indexed_decoder_boundaries;

injective symbol native_indexed_decoder_coefficient_cart
 : τ (@StrictTransfor Cat_cart NativeNerveCartesianFamily_cat
     geometric_nerve_coefficient_func native_nerve_coefficient_func);

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ native_indexed_decoder_coefficient_cart)
 ↪ native_simplex_decode_cart $C;

rule @tapp1_func _ _ _ _ $A $B
    (@strict_transfor _ _ _ _ native_indexed_decoder_coefficient_cart)
 ↪ native_indexed_decoder_left_hom $A $B;

// Preserve the same postcomposition cut as the whole Hom projection.
rule @tapp1_fapp0 _ _ _ _ $A $B
    (@strict_transfor _ _ _ _ native_indexed_decoder_coefficient_cart) $F
 ↪ @hom_postcomp_fapp0 NativeNerveCartesianFamily_cat NativeNerveCartesianFamily_cat
      (@id_func NativeNerveCartesianFamily_cat) (geometric_augmented_nerve_func $A)
      (geometric_augmented_nerve_func $B) (native_augmented_nerve_func $B)
      (native_simplex_decode_cart $B) (@geometric_nerve_coefficient_map $A $B $F);

symbol native_indexed_decoder_coefficient_transf
 : τ (@Transf Cat_cart NativeNerveCartesianFamily_cat
     geometric_nerve_coefficient_func native_nerve_coefficient_func)
≔ @strict_transfor _ _ _ _ native_indexed_decoder_coefficient_cart;
