/*
  Native nerve construction and laws.
  Audited source: native_cube_coefficient_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_coefficient_components;
require open emdash.emdash3_2_native_coefficient_reference_square;

symbol native_cube_face_coefficient_hom_path (A B : Cat) [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (Functor_cart_cat A B) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B p)))
    (@comp_cat_fapp0 _ _ _
      (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
        (CubicalLevel_cat A n) (CubicalLevel_cat B n) (CubicalLevel_cat B p) (@cube_face_action_func B p n f))
      (native_cube_level_map_func n A B))
    (@comp_cat_fapp0 _ _ _
      (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
        (CubicalLevel_cat B p) (CubicalLevel_cat A n) (CubicalLevel_cat A p) (@cube_face_action_func A p n f))
      (native_cube_level_map_func p A B)))
≔ native_coefficient_reference_hom_path (native_cube_level_coeff n) (native_cube_level_coeff p)
    (@native_cube_face_coefficient p n f) A B (@cube_face_action_func A p n f) (@cube_face_action_func B p n f)
    (@native_cube_face_component_path A p n f) (@native_cube_face_component_path B p n f);

symbol native_cube_face_coefficient_path [A B : Cat] (F : τ (Functor A B))
 [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (CubicalLevel_cat A n) (CubicalLevel_cat B p))
    (@comp_cat_fapp0 _ _ _ (@cube_face_action_func B p n f) (@native_cube_level_map A B n F))
    (@comp_cat_fapp0 _ _ _ (@native_cube_level_map A B p F) (@cube_face_action_func A p n f)))
≔ @eq_ap (Functor (Functor_cart_cat A B) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B p)))
    (Functor (CubicalLevel_cat A n) (CubicalLevel_cat B p))
    (λ H, @fapp0 _ _ H F) _ _ (@native_cube_face_coefficient_hom_path A B p n f);
