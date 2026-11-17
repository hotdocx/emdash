/*
  Native nerve construction and laws.
  Audited source: native_geometric_face_words.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_word_operators;
require open emdash.emdash3_2_native_cube_word_reversal;

symbol raw_left_geometric_face_shape [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n),
      Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
    (@id_func Terminal_cat)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)),
        @comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n walking_arrow_src) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)),
        @comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n walking_arrow_tgt) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)),
        native_geometric_keep_map p n previous) p n f;

// The native outside coordinate is the rightmost geometric tensor coordinate.
symbol raw_geometric_face_shape [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
≔ @raw_left_geometric_face_shape p n (@raw_cube_reverse p n f);

symbol geometric_cube_face_shape [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
≔ @raw_geometric_face_shape p n (@cube_face_code_raw p n f);

symbol geometric_cube_face_func [C : Cat] [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
≔ @oplax_precomp_func (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n) C
    (@geometric_cube_face_shape p n f);

symbol geometric_cube_face_hom (C : Cat) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p)))
≔ @fapp0 _ _ (@path_lift_func (CubeFaceCode p n)
    (Functor_cart_cat (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p)))
    (λ f : τ (CubeFaceCode p n), @geometric_cube_face_func C p n f);
