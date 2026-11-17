/*
  Native nerve construction and laws.
  Audited source: native_cube_indexed_decoder_boundaries.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_naturality;
require open emdash.emdash3_2_native_augmented_level_coefficients;
require open emdash.emdash3_2_native_nerve_coefficient_component_homs;
require open emdash.emdash3_2_native_comparison_coefficient_naturality;
require open emdash.emdash3_2_native_indexed_coefficient_inverse;
require open emdash.emdash3_2_strict_functor_actions;
require open emdash.emdash3_2;
require open emdash.emdash3_2_native_cube_coefficient_naturality;
require open emdash.emdash3_2_native_cube_level_coefficients;
require open emdash.emdash3_2_native_cart_valued_action_paths;
require open emdash.emdash3_2_native_profiled_inverse_selected;
require open emdash.emdash3_2_native_profiled_inverse_core;
require open emdash.emdash3_2_geometric_cube_coefficient_faces;
require open emdash.emdash3_2_native_left_curry_parameter_paths;
require open emdash.emdash3_2_native_join_reverse_recursive_admission;
require open emdash.emdash3_2_native_walking_shift;
require open emdash.emdash3_2_native_augmented_decoder_coefficient;
require open emdash.emdash3_2_native_cart_inverse_component_data;
require open emdash.emdash3_2_native_classified_inverse_component;
require open emdash.emdash3_2_native_cube_nerve_coefficient_component_homs;

symbol native_cube_indexed_decoder_left_hom (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
     (Hom_cat NativeCubeNerveCartesianFamily_cat (geometric_semicubical_nerve_func A) (semicubical_nerve_func B)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func NativeCubeNerveCartesianFamily_cat NativeCubeNerveCartesianFamily_cat
      (@id_func NativeCubeNerveCartesianFamily_cat) (geometric_semicubical_nerve_func A)
      (geometric_semicubical_nerve_func B) (semicubical_nerve_func B) (native_geometric_decode_cart B))
    (geometric_cube_nerve_coefficient_hom A B);
