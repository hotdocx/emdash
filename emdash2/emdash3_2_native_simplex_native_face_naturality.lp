/*
  Native nerve construction and laws.
  Audited source: native_simplex_native_face_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_face_recursion;

symbol native_simplex_drop_coefficient_naturality
 [H J : τ (Obj NativeFaceCoefficient_cat)] (U : τ (Hom NativeFaceCoefficient_cat H J))
 : τ (@= (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff H) J)
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H) H J
      U (native_simplex_drop_coeff H))
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H)
      (native_simplex_step_coeff J) J
      (native_simplex_drop_coeff J) (@native_simplex_step_transfor H J U)))
≔ @native_strict_component_path NativeFaceCoefficient_cat NativeFaceCoefficient_cat
    native_simplex_step_operator (@id_func NativeFaceCoefficient_cat)
    native_simplex_drop_operator H J U;

symbol native_simplex_apex_coefficient_naturality
 [H J : τ (Obj NativeFaceCoefficient_cat)] (U : τ (Hom NativeFaceCoefficient_cat H J))
 : τ (@= (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff H) (@id_func Cat_cart))
    (native_simplex_apex_coeff H)
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H)
      (native_simplex_step_coeff J) (@id_func Cat_cart)
      (native_simplex_apex_coeff J) (@native_simplex_step_transfor H J U)))
≔ @native_strict_component_path NativeFaceCoefficient_cat NativeFaceCoefficient_cat
    native_simplex_step_operator
    (@Const_func NativeFaceCoefficient_cat NativeFaceCoefficient_cat (@id_func Cat_cart))
    native_simplex_apex_operator H J U;
