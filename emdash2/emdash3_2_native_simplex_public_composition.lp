/*
  Native nerve construction and laws.
  Audited source: native_simplex_public_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_raw_composition;
require open emdash.emdash3_2_native_simplex_reverse_composition;
require open emdash.emdash3_2_native_simplex_decode_composition;

symbol native_simplex_face_composition_coeff [p q n : τ Nat_grpd]
 (g : τ (FaceCode (succ q) (succ n))) (f : τ (FaceCode (succ p) (succ q)))
 : τ (@= (NativeFaceCoeff p n)
    (@native_simplex_face_coeff p n (@face_comp (succ p) (succ q) (succ n) g f))
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_coeff n) (native_simplex_coeff q) (native_simplex_coeff p)
      (@native_simplex_face_coeff p q f) (@native_simplex_face_coeff q n g)))
≔ @eq_trans _ _ _ _
    (@eq_ap (RawFaceCode (succ p) (succ n)) (NativeFaceCoeff p n)
      (λ h : τ (RawFaceCode (succ p) (succ n)),
        @raw_prefix_native_simplex_face_coeff p n (@raw_simplex_reverse (succ p) (succ n) h))
      _ _ (@simplex_decode_composition (succ p) (succ q) (succ n) g f))
    (@eq_trans _ _ _ _
      (@eq_ap (RawFaceCode (succ p) (succ n)) (NativeFaceCoeff p n)
        (λ h : τ (RawFaceCode (succ p) (succ n)), @raw_prefix_native_simplex_face_coeff p n h)
        _ _ (@raw_simplex_reverse_composition (succ q) (succ n)
          (@face_code_raw (succ q) (succ n) g) (succ p) (@face_code_raw (succ p) (succ q) f)))
      (@native_raw_prefix_simplex_composition q n
        (@raw_simplex_reverse (succ q) (succ n) (@face_code_raw (succ q) (succ n) g))
        p (@raw_simplex_reverse (succ p) (succ q) (@face_code_raw (succ p) (succ q) f))));

symbol native_simplex_face_composition [C : Cat] [p q n : τ Nat_grpd]
 (g : τ (FaceCode (succ q) (succ n))) (f : τ (FaceCode (succ p) (succ q)))
 : τ (@= (Functor (native_simplex_cat C n) (native_simplex_cat C p))
    (@native_simplex_face_func C p n (@face_comp (succ p) (succ q) (succ n) g f))
    (@comp_cat_fapp0 (native_simplex_cat C n) (native_simplex_cat C q) (native_simplex_cat C p)
      (@native_simplex_face_func C p q f) (@native_simplex_face_func C q n g)))
≔ @eq_ap (NativeFaceCoeff p n) (Functor (native_simplex_cat C n) (native_simplex_cat C p))
    (λ U : τ (NativeFaceCoeff p n),
      @tapp0_fapp0 Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff p) C
        (@strict_transfor Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff p) U))
    _ _ (@native_simplex_face_composition_coeff p q n g f);

symbol native_simplex_actual_hom_composition [C : Cat] [p q n : τ Nat_grpd]
 (g : τ (FaceCode (succ q) (succ n))) (f : τ (FaceCode (succ p) (succ q)))
 : τ (@= (Functor (native_simplex_cat C n) (native_simplex_cat C p))
    (fapp0 (native_simplex_face_hom C n p) (@face_comp (succ p) (succ q) (succ n) g f))
    (@comp_cat_fapp0 (native_simplex_cat C n) (native_simplex_cat C q) (native_simplex_cat C p)
      (fapp0 (native_simplex_face_hom C q p) f) (fapp0 (native_simplex_face_hom C n q) g)))
≔ @native_simplex_face_composition C p q n g f;
