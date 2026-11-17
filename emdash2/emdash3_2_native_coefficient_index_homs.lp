/*
  Native nerve construction and laws.
  Audited source: native_coefficient_index_homs.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_naturality;
require open emdash.emdash3_2_native_augmented_level_coefficients;

symbol native_coefficient_index_left_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (native_augmented_simplex_cat A n) (native_augmented_simplex_cat A p) (native_augmented_simplex_cat B p)
      (@native_augmented_level_map A B p F))
    (@fapp1_func (Op_cat SemiDeltaPlus_cat) Cat_cart (native_augmented_nerve_func A) n p);

symbol native_coefficient_index_right_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (native_augmented_simplex_cat B p) (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n)
      (@native_augmented_level_map A B n F))
    (@fapp1_func (Op_cat SemiDeltaPlus_cat) Cat_cart (native_augmented_nerve_func B) n p);

symbol native_coefficient_index_point_path [A B : Cat] (F : τ (Functor A B))
 (n p : τ Nat_grpd) (f : τ (FaceCode p n))
 : τ (@= (Functor (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
    (fapp0 (@native_coefficient_index_left_hom A B F n p) f)
    (fapp0 (@native_coefficient_index_right_hom A B F n p) f))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison Cat_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat A p) (native_augmented_simplex_cat B p)
      (@native_augmented_level_map A B p F) _ _ (@native_augmented_nerve_action_path A n p f))
    (@eq_trans _ _ _ _ (@eq_sym _ _ _ (@native_augmented_coefficient_face_path A B F p n f))
      (@eq_sym _ _ _ (@native_join_precompose_comparison Cat_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n) (native_augmented_simplex_cat B p)
        (@native_augmented_level_map A B n F) _ _ (@native_augmented_nerve_action_path B n p f))));

symbol native_coefficient_index_hom_path [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
    (@native_coefficient_index_left_hom A B F n p) (@native_coefficient_index_right_hom A B F n p))
≔ @native_path_set_functor_ext (FaceCode p n) (@face_code_is_set p n)
    (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
    (@native_coefficient_index_left_hom A B F n p) (@native_coefficient_index_right_hom A B F n p)
    (λ f : τ (FaceCode p n), @native_coefficient_index_point_path A B F n p f);

symbol geometric_coefficient_index_left_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat A p) (geometric_augmented_simplex_cat B p)
      (@geometric_augmented_level_map A B p F))
    (@fapp1_func (Op_cat SemiDeltaPlus_cat) Cat_cart (geometric_augmented_nerve_func A) n p);

symbol geometric_coefficient_index_right_hom [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
≔ @comp_cat_fapp0 _ _ _
    (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (geometric_augmented_simplex_cat B p) (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B n)
      (@geometric_augmented_level_map A B n F))
    (@fapp1_func (Op_cat SemiDeltaPlus_cat) Cat_cart (geometric_augmented_nerve_func B) n p);

symbol geometric_coefficient_index_point_path [A B : Cat] (F : τ (Functor A B))
 (n p : τ Nat_grpd) (f : τ (FaceCode p n))
 : τ (@= (Functor (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
    (fapp0 (@geometric_coefficient_index_left_hom A B F n p) f)
    (fapp0 (@geometric_coefficient_index_right_hom A B F n p) f))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison Cat_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat A p) (geometric_augmented_simplex_cat B p)
      (@geometric_augmented_level_map A B p F) _ _ (@geometric_augmented_nerve_action_path A n p f))
    (@eq_trans _ _ _ _ (@eq_sym _ _ _ (@geometric_augmented_coefficient_face_path A B F p n f))
      (@eq_sym _ _ _ (@native_join_precompose_comparison Cat_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B n) (geometric_augmented_simplex_cat B p)
        (@geometric_augmented_level_map A B n F) _ _ (@geometric_augmented_nerve_action_path B n p f))));

symbol geometric_coefficient_index_hom_path [A B : Cat] (F : τ (Functor A B)) (n p : τ Nat_grpd)
 : τ (@= (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
    (@geometric_coefficient_index_left_hom A B F n p) (@geometric_coefficient_index_right_hom A B F n p))
≔ @native_path_set_functor_ext (FaceCode p n) (@face_code_is_set p n)
    (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
    (@geometric_coefficient_index_left_hom A B F n p) (@geometric_coefficient_index_right_hom A B F n p)
    (λ f : τ (FaceCode p n), @geometric_coefficient_index_point_path A B F n p f);
