/*
  Native nerve construction and laws.
  Audited source: native_simplex_face_endpoint_laws.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_keep_composition;

symbol native_simplex_drop_from_vertex_path [J : τ (Obj NativeFaceCoefficient_cat)]
 (U : τ (Hom NativeFaceCoefficient_cat (@id_func Cat_cart) J))
 : τ (@= (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff J)
    (@comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart) J
      U nerve_native_arrow_target_coeff)
    (@comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff (native_simplex_step_coeff J) J
      (native_simplex_drop_coeff J) (@native_simplex_step_transfor (@id_func Cat_cart) J U)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
      (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff J)
      (λ V : τ (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart)),
        @comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart) J U V)
      _ _ (@eq_sym _ _ _ native_simplex_target_unit_path))
    (@native_simplex_drop_coefficient_naturality (@id_func Cat_cart) J U);

symbol native_simplex_drop_vertex_endomorphism_path
 (U : τ (Hom NativeFaceCoefficient_cat (@id_func Cat_cart) (@id_func Cat_cart)))
 : τ (@= (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
    (@comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff nerve_native_arrow_coeff (@id_func Cat_cart)
      nerve_native_arrow_target_coeff (@native_simplex_step_transfor (@id_func Cat_cart) (@id_func Cat_cart) U))
    (@comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart) (@id_func Cat_cart)
      U nerve_native_arrow_target_coeff))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_simplex_drop_to_vertex_path (@id_func Cat_cart) U))
    (@eq_ap (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
      (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
      (λ V : τ (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart)),
        @comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart) (@id_func Cat_cart) U V)
      _ _ native_simplex_target_unit_path);

symbol NativeDropKeepLaw (p n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (NativeFaceCoeff p n) (λ U,
    @= (NativeFaceCoeff p (succ n))
      (@comp_fapp0 NativeFaceCoefficient_cat
        (native_simplex_coeff (succ n)) (native_simplex_coeff (succ p)) (native_simplex_coeff p)
        (native_simplex_drop_first_coeff p) (native_simplex_keep_coeff p n U))
      (@comp_fapp0 NativeFaceCoefficient_cat
        (native_simplex_coeff (succ n)) (native_simplex_coeff n) (native_simplex_coeff p)
        U (native_simplex_drop_first_coeff n)));

symbol native_simplex_drop_keep (p n : τ Nat_grpd) : τ (NativeDropKeepLaw p n)
≔ (λ p : τ Nat_grpd,
  @nat_elim (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeDropKeepLaw p n))
    (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeDropKeepLaw zero n)
    (λ U : τ (NativeFaceCoeff zero zero), native_simplex_drop_vertex_endomorphism_path U)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeDropKeepLaw zero n0),
      (λ U : τ (NativeFaceCoeff zero (succ n0)), @eq_sym _ _ _ (@native_simplex_drop_to_vertex_path (native_simplex_coeff (succ n0)) U))) n)
    (λ p0 : τ Nat_grpd, λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeDropKeepLaw p0 n)),
      (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeDropKeepLaw (succ p0) n)
    (λ U : τ (NativeFaceCoeff (succ p0) zero), @eq_sym _ _ _ (@native_simplex_drop_from_vertex_path (native_simplex_coeff (succ p0)) U))
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeDropKeepLaw (succ p0) n0),
      (λ U : τ (NativeFaceCoeff (succ p0) (succ n0)), @eq_sym _ _ _ (@native_simplex_drop_coefficient_naturality (native_simplex_coeff (succ n0)) (native_simplex_coeff (succ p0)) U))) n)) p) p n;

symbol NativeApexKeepLaw (p n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (NativeFaceCoeff p n) (λ U,
    @= (Hom NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (@id_func Cat_cart))
      (@comp_fapp0 NativeFaceCoefficient_cat
        (native_simplex_coeff (succ n)) (native_simplex_coeff (succ p)) (@id_func Cat_cart)
        (native_simplex_first_vertex_coeff p) (native_simplex_keep_coeff p n U))
      (native_simplex_first_vertex_coeff n));

symbol native_simplex_apex_keep (p n : τ Nat_grpd) : τ (NativeApexKeepLaw p n)
≔ (λ p : τ Nat_grpd,
  @nat_elim (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeApexKeepLaw p n))
    (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeApexKeepLaw zero n)
    (λ U : τ (NativeFaceCoeff zero zero), @eq_trans _ _ _ _ (@eq_sym _ _ _ (@native_simplex_apex_to_vertex_path (@id_func Cat_cart) U)) native_simplex_source_unit_path)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeApexKeepLaw zero n0),
      (λ U : τ (NativeFaceCoeff zero (succ n0)), @eq_sym _ _ _ (@native_simplex_apex_to_vertex_path (native_simplex_coeff (succ n0)) U))) n)
    (λ p0 : τ Nat_grpd, λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeApexKeepLaw p0 n)),
      (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeApexKeepLaw (succ p0) n)
    (λ U : τ (NativeFaceCoeff (succ p0) zero), @eq_trans _ _ _ _ (@eq_sym _ _ _ (@native_simplex_apex_coefficient_naturality (@id_func Cat_cart) (native_simplex_coeff (succ p0)) U)) native_simplex_source_unit_path)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeApexKeepLaw (succ p0) n0),
      (λ U : τ (NativeFaceCoeff (succ p0) (succ n0)), @eq_sym _ _ _ (@native_simplex_apex_coefficient_naturality (native_simplex_coeff (succ n0)) (native_simplex_coeff (succ p0)) U))) n)) p) p n;
