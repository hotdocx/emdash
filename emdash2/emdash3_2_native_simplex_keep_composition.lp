/*
  Native nerve construction and laws.
  Audited source: native_simplex_keep_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_triangle_coefficient_identities;

symbol NativeKeepCompositionLaw (p q n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (NativeFaceCoeff q n) (λ U,
    @Pi_grpd (NativeFaceCoeff p q) (λ V,
      @= (NativeFaceCoeff (succ p) (succ n))
        (@comp_fapp0 NativeFaceCoefficient_cat
          (native_simplex_coeff (succ n)) (native_simplex_coeff (succ q)) (native_simplex_coeff (succ p))
          (native_simplex_keep_coeff p q V) (native_simplex_keep_coeff q n U))
        (native_simplex_keep_coeff p n
          (@comp_fapp0 NativeFaceCoefficient_cat
            (native_simplex_coeff n) (native_simplex_coeff q) (native_simplex_coeff p) V U))));

symbol native_simplex_keep_composition (p q n : τ Nat_grpd)
 : τ (NativeKeepCompositionLaw p q n)
≔ (λ p : τ Nat_grpd,
  @nat_elim (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ q : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepCompositionLaw p q n)))
    (λ q : τ Nat_grpd,
  @nat_elim (λ q : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepCompositionLaw zero q n))
    (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeKeepCompositionLaw zero zero n)
    (λ U : τ (NativeFaceCoeff zero zero), λ V : τ (NativeFaceCoeff zero zero),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff zero) (native_simplex_coeff zero) (native_simplex_coeff zero) U V)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeKeepCompositionLaw zero zero n0),
      (λ U : τ (NativeFaceCoeff zero (succ n0)), λ V : τ (NativeFaceCoeff zero zero),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff (succ n0)) (native_simplex_coeff zero) (native_simplex_coeff zero) U V)) n)
    (λ q0 : τ Nat_grpd, λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepCompositionLaw zero q0 n)),
      (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeKeepCompositionLaw zero (succ q0) n)
    (λ U : τ (NativeFaceCoeff (succ q0) zero), λ V : τ (NativeFaceCoeff zero (succ q0)),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff zero) (native_simplex_coeff (succ q0)) (native_simplex_coeff zero) U V)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeKeepCompositionLaw zero (succ q0) n0),
      (λ U : τ (NativeFaceCoeff (succ q0) (succ n0)), λ V : τ (NativeFaceCoeff zero (succ q0)),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff (succ n0)) (native_simplex_coeff (succ q0)) (native_simplex_coeff zero) U V)) n)) q)
    (λ p0 : τ Nat_grpd, λ _ : τ (@Pi_grpd Nat_grpd (λ q : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepCompositionLaw p0 q n))),
      (λ q : τ Nat_grpd,
  @nat_elim (λ q : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepCompositionLaw (succ p0) q n))
    (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeKeepCompositionLaw (succ p0) zero n)
    (λ U : τ (NativeFaceCoeff zero zero), λ V : τ (NativeFaceCoeff (succ p0) zero),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff zero) (native_simplex_coeff zero) (native_simplex_coeff (succ p0)) U V)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeKeepCompositionLaw (succ p0) zero n0),
      (λ U : τ (NativeFaceCoeff zero (succ n0)), λ V : τ (NativeFaceCoeff (succ p0) zero),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff (succ n0)) (native_simplex_coeff zero) (native_simplex_coeff (succ p0)) U V)) n)
    (λ q0 : τ Nat_grpd, λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepCompositionLaw (succ p0) q0 n)),
      (λ n : τ Nat_grpd,
  @nat_elim (λ n : τ Nat_grpd, NativeKeepCompositionLaw (succ p0) (succ q0) n)
    (λ U : τ (NativeFaceCoeff (succ q0) zero), λ V : τ (NativeFaceCoeff (succ p0) (succ q0)),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff zero) (native_simplex_coeff (succ q0)) (native_simplex_coeff (succ p0)) U V)
    (λ n0 : τ Nat_grpd, λ _ : τ (NativeKeepCompositionLaw (succ p0) (succ q0) n0),
      (λ U : τ (NativeFaceCoeff (succ q0) (succ n0)), λ V : τ (NativeFaceCoeff (succ p0) (succ q0)),
      @nerve_generic_functor_composition NativeFaceCoefficient_cat NativeFaceCoefficient_cat native_simplex_step_operator
        (native_simplex_coeff (succ n0)) (native_simplex_coeff (succ q0)) (native_simplex_coeff (succ p0)) U V)) n)) q)) p) p q n;
