/*
  Native nerve construction and laws.
  Audited source: native_join_face_inverse_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_components;
require open emdash.emdash3_2_native_simplex_all_inverse;
require open emdash.emdash3_2_omega_equiv_inverse_square;

symbol native_join_face_decode_path [C : Cat] [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (@= (Functor (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C p))
    (@comp_cat_fapp0 (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape p) C) (native_simplex_cat C p)
      (native_join_simplex_decode C p) (@geometric_simplex_face_func C p n f))
    (@comp_cat_fapp0 (Functor_oplax_cat (native_join_simplex_shape n) C)
      (native_simplex_cat C n) (native_simplex_cat C p)
      (@native_simplex_face_func C p n f) (native_join_simplex_decode C n)))
≔ @omega_equiv_inverse_square_path Cat_cat
    (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape n) C)
    (native_simplex_cat C p) (Functor_oplax_cat (native_join_simplex_shape p) C)
    (@native_simplex_face_func C p n f) (@geometric_simplex_face_func C p n f)
    (native_join_simplex_encode C n) (native_join_simplex_encode C p)
    (native_simplex_omega_along C n) (native_simplex_omega_along C p)
    (@eq_sym _ _ _ (@native_join_face_encode_path C p n f));
