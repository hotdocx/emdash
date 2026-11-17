/*
  Native nerve construction and laws.
  Audited source: native_comparison_coefficient_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_decoder_coefficient;

symbol native_augmented_encode_coefficient_hom_path (A B : Cat) (m : τ Nat_grpd)
 : τ (@= (Functor (Functor_cart_cat A B) (Functor_cart_cat (native_augmented_simplex_cat A m) (geometric_augmented_simplex_cat B m)))
    (@comp_cat_fapp0 _ _ _
      (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (native_augmented_simplex_cat A m) (native_augmented_simplex_cat B m) (geometric_augmented_simplex_cat B m)
        (native_augmented_simplex_encode B m))
      (native_augmented_level_map_func m A B))
    (@comp_cat_fapp0 _ _ _
      (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (geometric_augmented_simplex_cat B m) (native_augmented_simplex_cat A m) (geometric_augmented_simplex_cat A m)
        (native_augmented_simplex_encode A m))
      (geometric_augmented_level_map_func m A B)))
≔ native_coefficient_reference_hom_path (native_augmented_level_coeff m) (geometric_augmented_level_coeff m)
    (native_augmented_encoder_coefficient m) A B
    (native_augmented_simplex_encode A m) (native_augmented_simplex_encode B m)
    (native_augmented_encoder_component_path A m) (native_augmented_encoder_component_path B m);
