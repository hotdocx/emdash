/*
  Native nerve construction and laws.
  Audited source: native_geometric_composition_controls.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_word_composition;

symbol geometric_cube_face_hom_identity (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C n))
    (fapp0 (geometric_cube_face_hom C n n) (@id (Op_cat SemiCubePlus_cat) n))
    (@id_func (nerve_geometric_cube_cat C n)))
≔ geometric_cube_face_identity C n;

symbol geometric_cube_face_hom_composition [C : Cat] [p q n : τ Nat_grpd]
 (f : τ (Hom (Op_cat SemiCubePlus_cat) q p))
 (g : τ (Hom (Op_cat SemiCubePlus_cat) n q))
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
    (fapp0 (geometric_cube_face_hom C n p) (@comp_fapp0 (Op_cat SemiCubePlus_cat) n q p f g))
    (@comp_cat_fapp0 _ _ _ (fapp0 (geometric_cube_face_hom C q p) f)
      (fapp0 (geometric_cube_face_hom C n q) g)))
≔ @eq_trans _ _ _ _
    (@eq_ap (CubeFaceCode p n) (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
      (λ h, @geometric_cube_face_func C p n h)
      _ _ (@eq_sym _ _ _ (@semi_cube_plus_comp_public_path p q n g f)))
    (@geometric_cube_face_composition C p q n g f);
