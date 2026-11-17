/*
  Native nerve construction and laws.
  Audited source: native_geometric_whole_family.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_index_hom_comparison;
require open emdash.emdash3_2_native_discrete_source_functor_eta;

injective symbol geometric_semicubical_nerve_func (C : Cat)
 : τ (Functor (Op_cat SemiCubePlus_cat) Cat_cart);

rule @fapp0 _ _ (@geometric_semicubical_nerve_func $C) $n
  ↪ nerve_geometric_cube_cat $C $n;

symbol geometric_semicubical_nerve_action [C : Cat] [n p : τ Nat_grpd]
 (f : τ (CubeFaceCode p n))
 : τ (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
≔ @fapp1_fapp0 (Op_cat SemiCubePlus_cat) Cat_cart
    (geometric_semicubical_nerve_func C) n p f;

// Declared defining observation of the synthetic family, not a derived
// nerve-comparison law. Runtime generic identity/composition keeps ownership.
constant symbol geometric_semicubical_nerve_action_path [C : Cat] [n p : τ Nat_grpd]
 (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
    (@geometric_semicubical_nerve_action C n p f) (@geometric_cube_face_func C p n f));

// These actual Hom composites retain both whole families.
symbol native_geometric_decode_family_right_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p)
      (Functor_cart_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
      (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p) (CubicalLevel_cat C p)
      (nerve_geometric_cube_decode C p))
    (@fapp1_func (Op_cat SemiCubePlus_cat) Cat_cart (geometric_semicubical_nerve_func C) n p);
