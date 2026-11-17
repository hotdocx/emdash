/*
  Native nerve construction and laws.
  Audited source: native_indexed_decoder_boundaries.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_naturality;
require open emdash.emdash3_2_native_augmented_level_coefficients;
require open emdash.emdash3_2_native_nerve_coefficient_component_homs;
require open emdash.emdash3_2_native_comparison_coefficient_naturality;
require open emdash.emdash3_2_strict_functor_actions;

symbol native_indexed_decoder_left_hom (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
     (Hom_cat NativeNerveCartesianFamily_cat (geometric_augmented_nerve_func A) (native_augmented_nerve_func B)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func NativeNerveCartesianFamily_cat NativeNerveCartesianFamily_cat
      (@id_func NativeNerveCartesianFamily_cat) (geometric_augmented_nerve_func A)
      (geometric_augmented_nerve_func B) (native_augmented_nerve_func B) (native_simplex_decode_cart B))
    (geometric_nerve_coefficient_hom A B);
