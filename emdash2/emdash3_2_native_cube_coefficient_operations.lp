/*
  Native nerve construction and laws.
  Audited source: native_cube_coefficient_operations.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_level_coefficients;
require open emdash.emdash3_2_native_simplex_triangle_faces;

symbol NativeCubeCoefficient_cat : Cat ≔ Functor_cart_cat Cat_cart Cat_cart;

symbol native_cube_source_coefficient (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_cube_level_coeff (succ n)) (native_cube_level_coeff n))
≔ @fapp1_fapp0 NativeCubeCoefficient_cat NativeCubeCoefficient_cat
    (@comp_cat_con_cart_func Cat_cart Cat_cart Cat_cart (native_cube_level_coeff n))
    nerve_native_arrow_coeff (@id_func Cat_cart) nerve_native_arrow_source_coeff;

symbol native_cube_target_coefficient (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_cube_level_coeff (succ n)) (native_cube_level_coeff n))
≔ @fapp1_fapp0 NativeCubeCoefficient_cat NativeCubeCoefficient_cat
    (@comp_cat_con_cart_func Cat_cart Cat_cart Cat_cart (native_cube_level_coeff n))
    nerve_native_arrow_coeff (@id_func Cat_cart) nerve_native_arrow_target_coeff;

symbol native_cube_keep_coefficient [p n : τ Nat_grpd]
 (U : τ (@StrictTransfor Cat_cart Cat_cart (native_cube_level_coeff n) (native_cube_level_coeff p)))
 : τ (@StrictTransfor Cat_cart Cat_cart (native_cube_level_coeff (succ n)) (native_cube_level_coeff (succ p)))
≔ @fapp1_fapp0 NativeCubeCoefficient_cat NativeCubeCoefficient_cat
    (@comp_cat_cov_cart_func Cat_cart Cat_cart Cat_cart nerve_native_arrow_coeff)
    (native_cube_level_coeff n) (native_cube_level_coeff p) U;

symbol native_cube_source_component_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C n))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C (@strict_transfor _ _ _ _ (native_cube_source_coefficient n)))
    (cubical_src_func (CubicalLevel_cat C n)))
≔ @eq_refl _ _;

symbol native_cube_target_component_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C n))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C (@strict_transfor _ _ _ _ (native_cube_target_coefficient n)))
    (cubical_tgt_func (CubicalLevel_cat C n)))
≔ @eq_refl _ _;

symbol native_cube_keep_component_path [p n : τ Nat_grpd]
 (U : τ (@StrictTransfor Cat_cart Cat_cart (native_cube_level_coeff n) (native_cube_level_coeff p))) (C : Cat)
 : τ (@= (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C (succ p)))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C (@strict_transfor _ _ _ _ (@native_cube_keep_coefficient p n U)))
    (@nerve_native_arrow_map (CubicalLevel_cat C n) (CubicalLevel_cat C p)
      (@tapp0_fapp0 Cat_cart Cat_cart _ _ C (@strict_transfor _ _ _ _ U))))
≔ @eq_refl _ _;
