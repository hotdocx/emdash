/*
  Native nerve construction and laws.
  Audited source: geometric_cube_coefficient_faces.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_geometric_cube_level_coefficients;
require open emdash.emdash3_2_native_oplax_shape_reindex;
require open emdash.emdash3_2_native_join_face_restriction;
require open emdash.emdash3_2_native_coefficient_reference_square;

symbol geometric_cube_face_coefficient [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@StrictTransfor Cat_cart Cat_cart (geometric_cube_level_coeff n) (geometric_cube_level_coeff p))
≔ @native_oplax_shape_reindex (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)
    (@geometric_cube_face_shape p n f);

symbol geometric_cube_face_component_path (C : Cat) [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C p))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
      (@strict_transfor _ _ _ _ (@geometric_cube_face_coefficient p n f)))
    (@geometric_cube_face_func C p n f))
≔ @native_oplax_shape_component_whole_path (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)
    C (@geometric_cube_face_shape p n f);

symbol geometric_cube_face_coefficient_hom_path (A B : Cat) [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (Functor_cart_cat A B)
     (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p)))
    (@comp_cat_fapp0 _ _ _
      (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
        (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B n) (nerve_geometric_cube_cat B p)
        (@geometric_cube_face_func B p n f)) (geometric_cube_level_map_func n A B))
    (@comp_cat_fapp0 _ _ _
      (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
        (nerve_geometric_cube_cat B p) (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat A p)
        (@geometric_cube_face_func A p n f)) (geometric_cube_level_map_func p A B)))
≔ native_coefficient_reference_hom_path (geometric_cube_level_coeff n) (geometric_cube_level_coeff p)
    (@geometric_cube_face_coefficient p n f) A B (@geometric_cube_face_func A p n f) (@geometric_cube_face_func B p n f)
    (@geometric_cube_face_component_path A p n f) (@geometric_cube_face_component_path B p n f);

symbol geometric_cube_face_coefficient_path [A B : Cat] (F : τ (Functor A B))
 [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p))
    (@comp_cat_fapp0 _ _ _ (@geometric_cube_face_func B p n f) (@geometric_cube_level_map A B n F))
    (@comp_cat_fapp0 _ _ _ (@geometric_cube_level_map A B p F) (@geometric_cube_face_func A p n f)))
≔ @eq_ap (Functor (Functor_cart_cat A B)
      (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p)))
    (Functor (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p))
    (λ H, @fapp0 _ _ H F) _ _ (@geometric_cube_face_coefficient_hom_path A B p n f);
