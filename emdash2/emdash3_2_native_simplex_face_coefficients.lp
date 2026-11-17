/*
  Native nerve construction and laws.
  Audited source: native_simplex_face_coefficients.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_drop_first;
require open emdash.emdash3_2_native_sigma_intro_family;

symbol NativeFaceCoefficient_cat : Cat ≔ Functor_cart_cat Cat_cart Cat_cart;

injective symbol native_simplex_drop_operator
 : τ (@StrictTransfor NativeFaceCoefficient_cat NativeFaceCoefficient_cat
      native_simplex_step_operator (@id_func NativeFaceCoefficient_cat));

injective symbol native_simplex_drop_coeff (H : τ (Obj NativeFaceCoefficient_cat))
 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_step_coeff H) H);

rule @tapp0_fapp0 _ _ _ _ $H (@strict_transfor _ _ _ _ native_simplex_drop_operator)
 ↪ native_simplex_drop_coeff $H;

rule @tapp0_fapp0 _ _ _ _ $C (@strict_transfor _ _ _ _ (native_simplex_drop_coeff $H))
 ↪ native_simplex_drop_apex $H $C;

injective symbol native_simplex_apex_operator
 : τ (@StrictTransfor NativeFaceCoefficient_cat NativeFaceCoefficient_cat
      native_simplex_step_operator (@Const_func NativeFaceCoefficient_cat NativeFaceCoefficient_cat (@id_func Cat_cart)));

injective symbol native_simplex_apex_coeff (H : τ (Obj NativeFaceCoefficient_cat))
 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_step_coeff H) (@id_func Cat_cart));

rule @tapp0_fapp0 _ _ _ _ $H (@strict_transfor _ _ _ _ native_simplex_apex_operator)
 ↪ native_simplex_apex_coeff $H;

rule @tapp0_fapp0 _ _ _ _ $C (@strict_transfor _ _ _ _ (native_simplex_apex_coeff $H))
 ↪ @native_negative_base_func (Op_cat $C) (native_simplex_step_family $H $C);

// Canonical coefficient-unit agreement. Both values are the same native
// total; their whole coherence is explicit here, not a pointwise theorem.
// This is a proof-time view only. Preserve both original runtime owners.
unif_rule native_simplex_step_coeff $I ≡ nerve_native_arrow_coeff
 ↪ [ $I ≡ @id Cat_cat Cat_cart ];

// Canonical unit agreement for the two coefficient projections. These are
// explicit whole constructor coherences, not pointwise extensionality.
// Only the actual identity coefficient is admitted, and runtime heads stay.
unif_rule native_simplex_drop_coeff $I ≡ nerve_native_arrow_target_coeff
 ↪ [ $I ≡ @id Cat_cat Cat_cart ];

unif_rule native_simplex_apex_coeff $I ≡ nerve_native_arrow_source_coeff
 ↪ [ $I ≡ @id Cat_cat Cat_cart ];

symbol native_simplex_drop_first_coeff (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_coeff (succ n)) (native_simplex_coeff n))
≔ @nat_elim
    (λ k : τ Nat_grpd, @StrictTransfor Cat_cart Cat_cart (native_simplex_coeff (succ k)) (native_simplex_coeff k))
    nerve_native_arrow_target_coeff
    (λ k : τ Nat_grpd, λ _ : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_coeff (succ k)) (native_simplex_coeff k)),
      native_simplex_drop_coeff (native_simplex_positive_coeff k)) n;

symbol native_simplex_first_vertex_coeff (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_coeff (succ n)) (@id_func Cat_cart))
≔ @nat_elim
    (λ k : τ Nat_grpd, @StrictTransfor Cat_cart Cat_cart (native_simplex_coeff (succ k)) (@id_func Cat_cart))
    nerve_native_arrow_source_coeff
    (λ k : τ Nat_grpd, λ _ : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_coeff (succ k)) (@id_func Cat_cart)),
      native_simplex_apex_coeff (native_simplex_positive_coeff k)) n;

symbol NativeFaceCoeff (p n : τ Nat_grpd) : Grpd
≔ @StrictTransfor Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff p);

symbol NativeKeepFaceCoeff (p n : τ Nat_grpd) : Grpd
≔ Function_grpd (NativeFaceCoeff p n) (NativeFaceCoeff (succ p) (succ n));

// Nat cases expose the original native-arrow zero boundary; no category or
// transformation-equality witness is an input to this lift.
symbol native_simplex_keep_coeff (p n : τ Nat_grpd) : τ (NativeKeepFaceCoeff p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepFaceCoeff p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, NativeKeepFaceCoeff zero n)
        (λ U : τ (NativeFaceCoeff zero zero), @native_simplex_step_transfor _ _ U)
        (λ k : τ Nat_grpd, λ _ : τ (NativeKeepFaceCoeff zero k),
          λ U : τ (NativeFaceCoeff zero (succ k)), @native_simplex_step_transfor _ _ U) n)
    (λ k : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeKeepFaceCoeff k n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, NativeKeepFaceCoeff (succ k) n)
          (λ U : τ (NativeFaceCoeff (succ k) zero), @native_simplex_step_transfor _ _ U)
          (λ m : τ Nat_grpd, λ _ : τ (NativeKeepFaceCoeff (succ k) m),
            λ U : τ (NativeFaceCoeff (succ k) (succ m)), @native_simplex_step_transfor _ _ U) n) p n;
