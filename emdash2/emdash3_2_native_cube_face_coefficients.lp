/*
  Native nerve construction and laws.
  Audited source: native_cube_face_coefficients.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_coefficient_operations;
require open emdash.emdash3_2_semicubical_face_action;

symbol NativeCubeFaceCoefficient (p n : τ Nat_grpd) : Grpd
≔ @StrictTransfor Cat_cart Cat_cart (native_cube_level_coeff n) (native_cube_level_coeff p);

symbol native_raw_cube_face_coefficient [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (NativeCubeFaceCoefficient p n)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n), NativeCubeFaceCoefficient p n)
    (@id NativeCubeCoefficient_cat (@id_func Cat_cart))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n), λ U : τ (NativeCubeFaceCoefficient p n),
      @comp_fapp0 NativeCubeCoefficient_cat (native_cube_level_coeff (succ n))
        (native_cube_level_coeff n) (native_cube_level_coeff p) U (native_cube_source_coefficient n))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n), λ U : τ (NativeCubeFaceCoefficient p n),
      @comp_fapp0 NativeCubeCoefficient_cat (native_cube_level_coeff (succ n))
        (native_cube_level_coeff n) (native_cube_level_coeff p) U (native_cube_target_coefficient n))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n), λ U : τ (NativeCubeFaceCoefficient p n),
      @native_cube_keep_coefficient p n U) p n f;

symbol native_cube_face_coefficient [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (NativeCubeFaceCoefficient p n)
≔ @native_raw_cube_face_coefficient p n (@cube_face_code_raw p n f);
