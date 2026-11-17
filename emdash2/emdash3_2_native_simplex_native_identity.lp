/*
  Native nerve construction and laws.
  Audited source: native_simplex_native_identity.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_identity_words;

symbol native_simplex_keep_identity_coeff (n : τ Nat_grpd)
 : τ (@= (NativeFaceCoeff (succ n) (succ n))
    (native_simplex_keep_coeff n n (@id NativeFaceCoefficient_cat (native_simplex_coeff n)))
    (@id NativeFaceCoefficient_cat (native_simplex_coeff (succ n))))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (NativeFaceCoeff (succ n) (succ n))
      (native_simplex_keep_coeff n n (@id NativeFaceCoefficient_cat (native_simplex_coeff n)))
      (@id NativeFaceCoefficient_cat (native_simplex_coeff (succ n))))
    (@nerve_generic_functor_unit NativeFaceCoefficient_cat NativeFaceCoefficient_cat
      native_simplex_step_operator (@id_func Cat_cart))
    (λ n : τ Nat_grpd,
      λ _ : τ (@= (NativeFaceCoeff (succ n) (succ n))
        (native_simplex_keep_coeff n n (@id NativeFaceCoefficient_cat (native_simplex_coeff n)))
        (@id NativeFaceCoefficient_cat (native_simplex_coeff (succ n)))),
      @nerve_generic_functor_unit NativeFaceCoefficient_cat NativeFaceCoefficient_cat
        native_simplex_step_operator (native_simplex_coeff (succ n))) n;

symbol native_prefix_simplex_identity_coeff (n : τ Nat_grpd)
 : τ (@= (NativeFaceCoeff n n)
    (@raw_prefix_native_simplex_face_coeff n n (native_raw_simplex_identity (succ n)))
    (@id NativeFaceCoefficient_cat (native_simplex_coeff n)))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (NativeFaceCoeff n n)
      (@raw_prefix_native_simplex_face_coeff n n (native_raw_simplex_identity (succ n)))
      (@id NativeFaceCoefficient_cat (native_simplex_coeff n)))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (NativeFaceCoeff n n)
        (@raw_prefix_native_simplex_face_coeff n n (native_raw_simplex_identity (succ n)))
        (@id NativeFaceCoefficient_cat (native_simplex_coeff n))),
      @eq_trans _ _ _ _
        (@eq_ap (NativeFaceCoeff n n) (NativeFaceCoeff (succ n) (succ n))
          (λ U : τ (NativeFaceCoeff n n), native_simplex_keep_coeff n n U) _ _ p)
        (native_simplex_keep_identity_coeff n)) n;

symbol native_simplex_face_identity_coeff (n : τ Nat_grpd)
 : τ (@= (NativeFaceCoeff n n)
    (@native_simplex_face_coeff n n (face_identity (succ n)))
    (@id NativeFaceCoefficient_cat (native_simplex_coeff n)))
≔ @eq_trans _ _ _ _
    (@eq_ap (RawFaceCode (succ n) (succ n)) (NativeFaceCoeff n n)
      (λ f : τ (RawFaceCode (succ n) (succ n)),
        @raw_prefix_native_simplex_face_coeff n n (@raw_simplex_reverse (succ n) (succ n) f))
      _ _ (native_simplex_public_identity_decode (succ n)))
    (@eq_trans _ _ _ _
      (@eq_ap (RawFaceCode (succ n) (succ n)) (NativeFaceCoeff n n)
        (λ f : τ (RawFaceCode (succ n) (succ n)), @raw_prefix_native_simplex_face_coeff n n f)
        _ _ (native_simplex_raw_identity_reverse (succ n)))
      (native_prefix_simplex_identity_coeff n));

symbol native_simplex_face_identity (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (native_simplex_cat C n) (native_simplex_cat C n))
    (@native_simplex_face_func C n n (face_identity (succ n)))
    (@id_func (native_simplex_cat C n)))
≔ @eq_ap (NativeFaceCoeff n n) (Functor (native_simplex_cat C n) (native_simplex_cat C n))
    (λ U : τ (NativeFaceCoeff n n),
      @tapp0_fapp0 Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff n) C
        (@strict_transfor Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff n) U))
    _ _ (native_simplex_face_identity_coeff n);
