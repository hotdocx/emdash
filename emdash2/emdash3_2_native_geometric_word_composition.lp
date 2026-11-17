/*
  Native nerve construction and laws.
  Audited source: native_geometric_word_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_left_word_composition;
require open emdash.emdash3_2_native_cube_reverse_composition;
require open emdash.emdash3_2_native_cube_public_decode_composition;
require open emdash.emdash3_2_native_oplax_precomp_composition;

symbol native_raw_geometric_composition [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q))
 : τ (@= (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
    (@raw_geometric_face_shape p n (@raw_cube_comp p q n g f))
    (@comp_cat_fapp0 _ _ _ (@raw_geometric_face_shape q n g) (@raw_geometric_face_shape p q f)))
≔ @eq_trans _ _ _ _
    (@eq_ap (RawCubeFaceCode p n) (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
      (λ h, @raw_left_geometric_face_shape p n h) _ _ (@raw_cube_reverse_composition q n g p f))
    (@native_raw_left_geometric_composition q n (@raw_cube_reverse q n g) p (@raw_cube_reverse p q f));

symbol geometric_cube_face_shape_composition [p q n : τ Nat_grpd]
 (g : τ (CubeFaceCode q n)) (f : τ (CubeFaceCode p q))
 : τ (@= (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
    (@geometric_cube_face_shape p n (@cube_face_comp p q n g f))
    (@comp_cat_fapp0 _ _ _ (@geometric_cube_face_shape q n g) (@geometric_cube_face_shape p q f)))
≔ @eq_trans _ _ _ _
    (@eq_ap (RawCubeFaceCode p n) (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
      (λ h, @raw_geometric_face_shape p n h) _ _ (@cube_decode_composition p q n g f))
    (@native_raw_geometric_composition p q n (@cube_face_code_raw q n g) (@cube_face_code_raw p q f));

symbol geometric_cube_face_composition [C : Cat] [p q n : τ Nat_grpd]
 (g : τ (CubeFaceCode q n)) (f : τ (CubeFaceCode p q))
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
    (@geometric_cube_face_func C p n (@cube_face_comp p q n g f))
    (@comp_cat_fapp0 _ _ _ (@geometric_cube_face_func C p q f) (@geometric_cube_face_func C q n g)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
      (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
      (λ H, @oplax_precomp_func (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n) C H)
      _ _ (@geometric_cube_face_shape_composition p q n g f))
    (@eq_sym _ _ _ (@nerve_oplax_precomp_comp_path
      (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat q) (nerve_geometric_shape_cat n) C
      (@geometric_cube_face_shape p q f) (@geometric_cube_face_shape q n g)));
