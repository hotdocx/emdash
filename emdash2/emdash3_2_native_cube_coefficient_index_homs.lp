/*
  Native nerve construction and laws.
  Audited source: native_cube_coefficient_index_homs.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_naturality;
require open emdash.emdash3_2_native_augmented_level_coefficients;
require open emdash.emdash3_2_native_nerve_coefficient_component_homs;
require open emdash.emdash3_2_native_comparison_coefficient_naturality;
require open emdash.emdash3_2_native_indexed_coefficient_inverse;
require open emdash.emdash3_2_strict_functor_actions;
require open emdash.emdash3_2;
require open emdash.emdash3_2_native_cube_coefficient_naturality;
require open emdash.emdash3_2_native_cube_level_coefficients;
require open emdash.emdash3_2_native_cart_valued_action_paths;
require open emdash.emdash3_2_native_profiled_inverse_selected;
require open emdash.emdash3_2_native_profiled_inverse_core;
require open emdash.emdash3_2_geometric_cube_coefficient_faces;
require open emdash.emdash3_2_native_left_curry_parameter_paths;
require open emdash.emdash3_2_native_join_reverse_recursive_admission;
require open emdash.emdash3_2_native_walking_shift;
require open emdash.emdash3_2_native_augmented_decoder_coefficient;
require open emdash.emdash3_2_native_cart_inverse_component_data;
require open emdash.emdash3_2_native_classified_inverse_component;

symbol native_cube_coefficient_index_left_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (CubicalLevel_cat A n) (CubicalLevel_cat A p) (CubicalLevel_cat B p)
      (@native_cube_level_map A B p F))
    (@fapp1_func (Op_cat SemiCubePlus_cat) Cat_cart (semicubical_nerve_func A) n p);

symbol native_cube_coefficient_index_right_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (CubicalLevel_cat B p) (CubicalLevel_cat A n) (CubicalLevel_cat B n)
      (@native_cube_level_map A B n F))
    (@fapp1_func (Op_cat SemiCubePlus_cat) Cat_cart (semicubical_nerve_func B) n p);

symbol native_cube_coefficient_index_point_path [A B : Cat] (F : τ (Functor A B))
 (n p : τ Nat_grpd) (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (CubicalLevel_cat A n) (CubicalLevel_cat B p))
    (fapp0 (@native_cube_coefficient_index_left_hom A B F n p) f)
    (fapp0 (@native_cube_coefficient_index_right_hom A B F n p) f))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison Cat_cat (CubicalLevel_cat A n) (CubicalLevel_cat A p) (CubicalLevel_cat B p)
      (@native_cube_level_map A B p F) _ _ (@semicubical_nerve_action_path A n p f))
    (@eq_trans _ _ _ _ (@eq_sym _ _ _ (@native_cube_face_coefficient_path A B F p n f))
      (@eq_sym _ _ _ (@native_join_precompose_comparison Cat_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n) (CubicalLevel_cat B p)
        (@native_cube_level_map A B n F) _ _ (@semicubical_nerve_action_path B n p f))));

symbol native_cube_coefficient_index_hom_path [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B p)))
    (@native_cube_coefficient_index_left_hom A B F n p) (@native_cube_coefficient_index_right_hom A B F n p))
≔ @native_path_set_functor_ext (CubeFaceCode p n) (@cube_face_code_is_set p n)
    (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B p))
    (@native_cube_coefficient_index_left_hom A B F n p) (@native_cube_coefficient_index_right_hom A B F n p)
    (λ f : τ (CubeFaceCode p n), @native_cube_coefficient_index_point_path A B F n p f);

symbol geometric_cube_coefficient_index_left_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p) (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat A p) (nerve_geometric_cube_cat B p)
      (@geometric_cube_level_map A B p F))
    (@fapp1_func (Op_cat SemiCubePlus_cat) Cat_cart (geometric_semicubical_nerve_func A) n p);

symbol geometric_cube_coefficient_index_right_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p) (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (nerve_geometric_cube_cat B p) (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B n)
      (@geometric_cube_level_map A B n F))
    (@fapp1_func (Op_cat SemiCubePlus_cat) Cat_cart (geometric_semicubical_nerve_func B) n p);

symbol geometric_cube_coefficient_index_point_path [A B : Cat] (F : τ (Functor A B))
 (n p : τ Nat_grpd) (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p))
    (fapp0 (@geometric_cube_coefficient_index_left_hom A B F n p) f)
    (fapp0 (@geometric_cube_coefficient_index_right_hom A B F n p) f))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison Cat_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat A p) (nerve_geometric_cube_cat B p)
      (@geometric_cube_level_map A B p F) _ _ (@geometric_semicubical_nerve_action_path A n p f))
    (@eq_trans _ _ _ _ (@eq_sym _ _ _ (@geometric_cube_face_coefficient_path A B F p n f))
      (@eq_sym _ _ _ (@native_join_precompose_comparison Cat_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B n) (nerve_geometric_cube_cat B p)
        (@geometric_cube_level_map A B n F) _ _ (@geometric_semicubical_nerve_action_path B n p f))));

symbol geometric_cube_coefficient_index_hom_path [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiCubePlus_cat) n p) (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p)))
    (@geometric_cube_coefficient_index_left_hom A B F n p) (@geometric_cube_coefficient_index_right_hom A B F n p))
≔ @native_path_set_functor_ext (CubeFaceCode p n) (@cube_face_code_is_set p n)
    (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B p))
    (@geometric_cube_coefficient_index_left_hom A B F n p) (@geometric_cube_coefficient_index_right_hom A B F n p)
    (λ f : τ (CubeFaceCode p n), @geometric_cube_coefficient_index_point_path A B F n p f);
