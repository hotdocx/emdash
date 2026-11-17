/*
  Native nerve construction and laws.
  Audited source: native_simplex_triangle_coefficient_identities.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_coefficient_unit_paths;

// Prove the unit-specialized naturality before using it on named faces.
// This avoids relying on automatic congruence of custom unification views.
symbol native_simplex_drop_to_vertex_path [H : τ (Obj NativeFaceCoefficient_cat)]
 (U : τ (Hom NativeFaceCoefficient_cat H (@id_func Cat_cart)))
 : τ (@= (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff H) (@id_func Cat_cart))
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H) H (@id_func Cat_cart)
      U (native_simplex_drop_coeff H))
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H)
      (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart)
      nerve_native_arrow_target_coeff (@native_simplex_step_transfor H (@id_func Cat_cart) U)))
≔ @eq_trans _ _ _ _ (@native_simplex_drop_coefficient_naturality H (@id_func Cat_cart) U)
    (@eq_ap (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart))
      (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff H) (@id_func Cat_cart))
      (λ V : τ (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart)),
        @comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H)
          (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart)
          V (@native_simplex_step_transfor H (@id_func Cat_cart) U))
      _ _ native_simplex_target_unit_path);

symbol native_simplex_apex_to_vertex_path [H : τ (Obj NativeFaceCoefficient_cat)]
 (U : τ (Hom NativeFaceCoefficient_cat H (@id_func Cat_cart)))
 : τ (@= (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff H) (@id_func Cat_cart))
    (native_simplex_apex_coeff H)
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H)
      (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart)
      nerve_native_arrow_source_coeff (@native_simplex_step_transfor H (@id_func Cat_cart) U)))
≔ @eq_trans _ _ _ _ (@native_simplex_apex_coefficient_naturality H (@id_func Cat_cart) U)
    (@eq_ap (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart))
      (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff H) (@id_func Cat_cart))
      (λ V : τ (Hom NativeFaceCoefficient_cat (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart)),
        @comp_fapp0 NativeFaceCoefficient_cat (native_simplex_step_coeff H)
          (native_simplex_step_coeff (@id_func Cat_cart)) (@id_func Cat_cart)
          V (@native_simplex_step_transfor H (@id_func Cat_cart) U))
      _ _ native_simplex_source_unit_path);
