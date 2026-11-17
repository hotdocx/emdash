/*
  Native nerve construction and laws.
  Audited source: native_simplex_face_recursion.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_face_coefficients;
require open emdash.emdash3_2_native_simplex_face_reversal;

injective symbol raw_prefix_native_simplex_face_coeff [p n : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ n))) : τ (NativeFaceCoeff p n);

rule @raw_prefix_native_simplex_face_coeff _ _ (@raw_face_keep zero zero raw_face_nil)
 ↪ @id NativeFaceCoefficient_cat (@id_func Cat_cart);

rule @raw_prefix_native_simplex_face_coeff _ _ (@raw_face_skip (succ $p) (succ $n) $f)
 ↪ @comp_fapp0 NativeFaceCoefficient_cat
      (native_simplex_coeff (succ $n)) (native_simplex_coeff $n) (native_simplex_coeff $p)
      (@raw_prefix_native_simplex_face_coeff $p $n $f) (native_simplex_drop_first_coeff $n);

rule @raw_prefix_native_simplex_face_coeff _ _ (@raw_face_keep (succ $p) (succ $n) $f)
 ↪ native_simplex_keep_coeff $p $n (@raw_prefix_native_simplex_face_coeff $p $n $f);

rule @raw_prefix_native_simplex_face_coeff _ _ (@raw_face_keep zero (succ $n) _)
 ↪ native_simplex_first_vertex_coeff $n;

symbol native_simplex_face_coeff [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n))) : τ (NativeFaceCoeff p n)
≔ @raw_prefix_native_simplex_face_coeff p n
    (@raw_simplex_reverse (succ p) (succ n) (@face_code_raw (succ p) (succ n) f));

symbol native_simplex_face_func [C : Cat] [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (Functor (native_simplex_cat C n) (native_simplex_cat C p))
≔ @tapp0_fapp0 Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff p) C
    (@strict_transfor Cat_cart Cat_cart (native_simplex_coeff n) (native_simplex_coeff p)
      (@native_simplex_face_coeff p n f));

symbol native_simplex_face_hom (C : Cat) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p))
    (Functor_cart_cat (native_simplex_cat C n) (native_simplex_cat C p)))
≔ @fapp0 _ _ (@path_lift_func (FaceCode (succ p) (succ n))
    (Functor_cart_cat (native_simplex_cat C n) (native_simplex_cat C p)))
    (λ f : τ (FaceCode (succ p) (succ n)), @native_simplex_face_func C p n f);
