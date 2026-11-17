/*
  Native nerve construction and laws.
  Audited source: native_join_actual_index_homs.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_inverse_paths;
require open emdash.emdash3_2_native_discrete_source_functor_eta;

symbol native_join_encode_left_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p)) (Functor_cart_cat (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape p) C)))
≔ @comp_cat_fapp0 _ _ _ (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
      (native_simplex_cat C n) (native_simplex_cat C p) (Functor_oplax_cat (native_join_simplex_shape p) C) (native_join_simplex_encode C p)) (native_simplex_face_hom C n p);

symbol native_join_encode_right_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p)) (Functor_cart_cat (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape p) C)))
≔ @comp_cat_fapp0 _ _ _ (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
      (Functor_oplax_cat (native_join_simplex_shape p) C) (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape n) C) (native_join_simplex_encode C n)) (geometric_simplex_face_hom C n p);

symbol native_join_encode_hom_point_path [C : Cat] (n p : τ Nat_grpd)
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (@= (Functor (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape p) C))
    (fapp0 (@native_join_encode_left_hom C n p) f)
    (fapp0 (@native_join_encode_right_hom C n p) f))
≔ @eq_sym _ _ _ (@native_join_face_encode_path C p n f);

symbol native_join_encode_hom_path [C : Cat] (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p)) (Functor_cart_cat (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape p) C)))
    (@native_join_encode_left_hom C n p) (@native_join_encode_right_hom C n p))
≔ @native_path_set_functor_ext (FaceCode (succ p) (succ n)) (@face_code_is_set (succ p) (succ n))
    (Functor_cart_cat (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape p) C)) (@native_join_encode_left_hom C n p) (@native_join_encode_right_hom C n p)
    (λ f : τ (FaceCode (succ p) (succ n)), @native_join_encode_hom_point_path C n p f);

symbol native_join_decode_left_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p)) (Functor_cart_cat (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C p)))
≔ @comp_cat_fapp0 _ _ _ (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
      (native_simplex_cat C p) (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C n) (native_join_simplex_decode C n)) (native_simplex_face_hom C n p);

symbol native_join_decode_right_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p)) (Functor_cart_cat (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C p)))
≔ @comp_cat_fapp0 _ _ _ (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
      (Functor_oplax_cat (native_join_simplex_shape n) C) (Functor_oplax_cat (native_join_simplex_shape p) C) (native_simplex_cat C p) (native_join_simplex_decode C p)) (geometric_simplex_face_hom C n p);

symbol native_join_decode_hom_point_path [C : Cat] (n p : τ Nat_grpd)
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (@= (Functor (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C p))
    (fapp0 (@native_join_decode_left_hom C n p) f)
    (fapp0 (@native_join_decode_right_hom C n p) f))
≔ @eq_sym _ _ _ (@native_join_face_decode_path C p n f);

symbol native_join_decode_hom_path [C : Cat] (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p)) (Functor_cart_cat (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C p)))
    (@native_join_decode_left_hom C n p) (@native_join_decode_right_hom C n p))
≔ @native_path_set_functor_ext (FaceCode (succ p) (succ n)) (@face_code_is_set (succ p) (succ n))
    (Functor_cart_cat (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C p)) (@native_join_decode_left_hom C n p) (@native_join_decode_right_hom C n p)
    (λ f : τ (FaceCode (succ p) (succ n)), @native_join_decode_hom_point_path C n p f);
