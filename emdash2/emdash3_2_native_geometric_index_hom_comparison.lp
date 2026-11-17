/*
  Native nerve construction and laws.
  Audited source: native_geometric_index_hom_comparison.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_walking_all_words;
require open emdash.emdash3_2_native_postcomposition_laxity;

symbol native_geometric_decode_left_code [C : Cat] (n p : τ Nat_grpd)
 : τ (Function_grpd (CubeFaceCode p n) (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
≔ λ f : τ (CubeFaceCode p n),
    @comp_cat_fapp0 _ _ _ (@cube_face_action_func C p n f) (nerve_geometric_cube_decode C n);

symbol native_geometric_decode_right_code [C : Cat] (n p : τ Nat_grpd)
 : τ (Function_grpd (CubeFaceCode p n) (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
≔ λ f : τ (CubeFaceCode p n),
    @comp_cat_fapp0 _ _ _ (nerve_geometric_cube_decode C p) (@geometric_cube_face_func C p n f);

symbol native_geometric_decode_code_path [C : Cat] (n p : τ Nat_grpd)
 : τ (@= (Function_grpd (CubeFaceCode p n) (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
    (@native_geometric_decode_left_code C n p) (@native_geometric_decode_right_code C n p))
≔ @PiFunext (CubeFaceCode p n)
    (λ _ : τ (CubeFaceCode p n), Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
    (@native_geometric_decode_left_code C n p) (@native_geometric_decode_right_code C n p)
    (λ f : τ (CubeFaceCode p n), @native_geometric_face_decode_path C p n f);

symbol native_geometric_decode_left_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
≔ @path_lift_fapp0 (CubeFaceCode p n)
    (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
    (@native_geometric_decode_left_code C n p);

symbol native_geometric_decode_right_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
≔ @path_lift_fapp0 (CubeFaceCode p n)
    (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
    (@native_geometric_decode_right_code C n p);

symbol native_geometric_decode_hom_path [C : Cat] (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
    (@native_geometric_decode_left_hom C n p) (@native_geometric_decode_right_hom C n p))
≔ @eq_ap
    (Function_grpd (CubeFaceCode p n) (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
    (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
    (λ h, @path_lift_fapp0 (CubeFaceCode p n)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)) h)
    _ _ (@native_geometric_decode_code_path C n p);

symbol native_geometric_encode_left_code [C : Cat] (n p : τ Nat_grpd)
 : τ (Function_grpd (CubeFaceCode p n) (Functor (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
≔ λ f : τ (CubeFaceCode p n),
    @comp_cat_fapp0 _ _ _ (nerve_geometric_cube_encode C p) (@cube_face_action_func C p n f);

symbol native_geometric_encode_right_code [C : Cat] (n p : τ Nat_grpd)
 : τ (Function_grpd (CubeFaceCode p n) (Functor (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
≔ λ f : τ (CubeFaceCode p n),
    @comp_cat_fapp0 _ _ _ (@geometric_cube_face_func C p n f) (nerve_geometric_cube_encode C n);

symbol native_geometric_encode_code_path [C : Cat] (n p : τ Nat_grpd)
 : τ (@= (Function_grpd (CubeFaceCode p n) (Functor (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
    (@native_geometric_encode_left_code C n p) (@native_geometric_encode_right_code C n p))
≔ @PiFunext (CubeFaceCode p n)
    (λ _ : τ (CubeFaceCode p n), Functor (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p))
    (@native_geometric_encode_left_code C n p) (@native_geometric_encode_right_code C n p)
    (λ f : τ (CubeFaceCode p n), @native_geometric_face_encode_path C p n f);

symbol native_geometric_encode_left_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
≔ @path_lift_fapp0 (CubeFaceCode p n)
    (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p))
    (@native_geometric_encode_left_code C n p);

symbol native_geometric_encode_right_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
≔ @path_lift_fapp0 (CubeFaceCode p n)
    (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p))
    (@native_geometric_encode_right_code C n p);

symbol native_geometric_encode_hom_path [C : Cat] (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
    (@native_geometric_encode_left_hom C n p) (@native_geometric_encode_right_hom C n p))
≔ @eq_ap
    (Function_grpd (CubeFaceCode p n) (Functor (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
    (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)))
    (λ h, @path_lift_fapp0 (CubeFaceCode p n)
      (Functor_cart_cat (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p)) h)
    _ _ (@native_geometric_encode_code_path C n p);
