/*
  Native nerve construction and laws.
  Audited source: native_simplex_coefficient_unit_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_face_coefficients;
require open emdash.emdash3_2_native_simplex_native_face_naturality;

symbol native_simplex_target_unit_path
 : τ (@= (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
    (native_simplex_drop_coeff (@id_func Cat_cart)) nerve_native_arrow_target_coeff)
≔ @eq_refl _ _;

symbol native_simplex_source_unit_path
 : τ (@= (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
    (native_simplex_apex_coeff (@id_func Cat_cart)) nerve_native_arrow_source_coeff)
≔ @eq_refl _ _;
