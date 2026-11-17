/*
  Native nerve construction and laws.
  Audited source: native_join_geometric_face_coherence.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_inverse_paths;
require open emdash.emdash3_2_native_simplex_native_identity;
require open emdash.emdash3_2_native_simplex_public_composition;

symbol geometric_simplex_face_identity_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape n) C))
    (@geometric_simplex_face_func C n n (face_identity (succ n)))
    (@id_func (Functor_oplax_cat (native_join_simplex_shape n) C)))
≔ @omega_equiv_precomp_reflect_path Cat_cat (native_simplex_cat C n)
    (Functor_oplax_cat (native_join_simplex_shape n) C)
    (native_join_simplex_encode C n) (native_simplex_omega_along C n)
    (Functor_oplax_cat (native_join_simplex_shape n) C)
    (@geometric_simplex_face_func C n n (face_identity (succ n)))
    (@id_func (Functor_oplax_cat (native_join_simplex_shape n) C))
    (@eq_trans _ _ _ _ (@native_join_face_encode_path C n n (face_identity (succ n)))
      (@native_join_postcompose_comparison Cat_cat (native_simplex_cat C n) (native_simplex_cat C n)
        (Functor_oplax_cat (native_join_simplex_shape n) C) (native_join_simplex_encode C n)
        _ _ (native_simplex_face_identity C n)));

symbol geometric_simplex_face_composition_path [C : Cat] [p q n : τ Nat_grpd]
 (g : τ (FaceCode (succ q) (succ n))) (f : τ (FaceCode (succ p) (succ q)))
 : τ (@= (Functor (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape p) C))
    (@geometric_simplex_face_func C p n (@face_comp (succ p) (succ q) (succ n) g f))
    (@comp_cat_fapp0 (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape q) C) (Functor_oplax_cat (native_join_simplex_shape p) C)
      (@geometric_simplex_face_func C p q f) (@geometric_simplex_face_func C q n g)))
≔ @omega_equiv_precomp_reflect_path Cat_cat (native_simplex_cat C n)
    (Functor_oplax_cat (native_join_simplex_shape n) C)
    (native_join_simplex_encode C n) (native_simplex_omega_along C n)
    (Functor_oplax_cat (native_join_simplex_shape p) C)
    (@geometric_simplex_face_func C p n (@face_comp (succ p) (succ q) (succ n) g f))
    (@comp_cat_fapp0 (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape q) C) (Functor_oplax_cat (native_join_simplex_shape p) C)
      (@geometric_simplex_face_func C p q f) (@geometric_simplex_face_func C q n g))
    (@eq_trans _ _ _ _ (@native_join_face_encode_path C p n (@face_comp (succ p) (succ q) (succ n) g f))
      (@eq_trans _ _ _ _
        (@native_join_postcompose_comparison Cat_cat (native_simplex_cat C n) (native_simplex_cat C p)
          (Functor_oplax_cat (native_join_simplex_shape p) C) (native_join_simplex_encode C p)
          _ _ (@native_simplex_face_composition C p q n g f))
        (@eq_sym _ _ _ (@native_join_comparison_paste Cat_cat
          (native_simplex_cat C p) (native_simplex_cat C q) (native_simplex_cat C n)
          (Functor_oplax_cat (native_join_simplex_shape p) C)
          (Functor_oplax_cat (native_join_simplex_shape q) C)
          (Functor_oplax_cat (native_join_simplex_shape n) C)
          (native_join_simplex_encode C p) (native_join_simplex_encode C q) (native_join_simplex_encode C n)
          (@native_simplex_face_func C p q f) (@native_simplex_face_func C q n g)
          (@geometric_simplex_face_func C p q f) (@geometric_simplex_face_func C q n g)
          (@native_join_face_encode_path C p q f) (@native_join_face_encode_path C q n g)))));
