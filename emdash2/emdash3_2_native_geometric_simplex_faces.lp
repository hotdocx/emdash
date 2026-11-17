/*
  Native nerve construction and laws.
  Audited source: native_geometric_simplex_faces.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_face_reversal;
require open emdash.emdash3_2_native_simplex_face_operators;
require open emdash.emdash3_2_diagram_evaluation;

injective symbol raw_prefix_simplex_face_shape [p n : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ n)))
 : τ (Functor (native_join_simplex_shape p) (native_join_simplex_shape n));

rule @raw_prefix_simplex_face_shape _ _ (@raw_face_keep zero zero raw_face_nil)
 ↪ @id_func Terminal_cat;

rule @raw_prefix_simplex_face_shape _ _ (@raw_face_skip (succ $p) (succ $n) $f)
 ↪ @comp_cat_fapp0 _ _ _ (native_join_tail_inclusion $n) (@raw_prefix_simplex_face_shape $p $n $f);

rule @raw_prefix_simplex_face_shape _ _ (@raw_face_keep (succ $p) (succ $n) $f)
 ↪ native_join_successor_map $p $n (@raw_prefix_simplex_face_shape $p $n $f);

rule @raw_prefix_simplex_face_shape _ _ (@raw_face_keep zero (succ $n) _)
 ↪ native_join_apex_inclusion $n;

// Public codes retain the original vertex order, despite prepending apices.
symbol geometric_simplex_face_shape [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (Functor (native_join_simplex_shape p) (native_join_simplex_shape n))
≔ @raw_prefix_simplex_face_shape p n
    (@raw_simplex_reverse (succ p) (succ n) (@face_code_raw (succ p) (succ n) f));

symbol geometric_simplex_face_func [C : Cat] [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (Functor (Functor_oplax_cat (native_join_simplex_shape n) C)
     (Functor_oplax_cat (native_join_simplex_shape p) C))
≔ @oplax_precomp_func (native_join_simplex_shape p) (native_join_simplex_shape n) C
    (@geometric_simplex_face_shape p n f);

symbol geometric_simplex_face_hom (C : Cat) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) (succ n) (succ p))
    (Functor_cart_cat (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape p) C)))
≔ @fapp0 _ _ (@path_lift_func (FaceCode (succ p) (succ n))
    (Functor_cart_cat (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape p) C)))
    (λ f : τ (FaceCode (succ p) (succ n)), @geometric_simplex_face_func C p n f);
