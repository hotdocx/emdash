/*
  Native nerve construction and laws.
  Audited source: native_cube_nerve_coefficient_component_homs.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_nerve_component_evaluation;

symbol native_cube_nerve_coefficient_component_hom (A B : Cat) (n : τ Nat_grpd)
 : τ (Functor (Functor_cart_cat A B) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n)))
≔ @comp_cat_fapp0 (Functor_cart_cat A B)
    (Hom_cat NativeCubeNerveCartesianFamily_cat (semicubical_nerve_func A) (semicubical_nerve_func B))
    (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n))
    (@fapp1_func NativeCubeNerveCartesianFamily_cat Cat_cart (native_cube_nerve_component_evaluation n)
      (semicubical_nerve_func A) (semicubical_nerve_func B))
    (native_cube_nerve_coefficient_hom A B);

// Whole evaluation is the defining higher-parameter action interface.
constant symbol native_cube_nerve_coefficient_component_hom_path (A B : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (Functor_cart_cat A B) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n)))
    (native_cube_nerve_coefficient_component_hom A B n) (native_cube_level_map_func n A B));
