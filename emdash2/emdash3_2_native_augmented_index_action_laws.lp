/*
  Native nerve construction and laws.
  Audited source: native_augmented_index_action_laws.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_vertex_coherence_types;
require open emdash.emdash3_2_native_const_source_graph_prefix;
require open emdash.emdash3_2_native_shape_reindex_derived;
require open emdash.emdash3_2_native_oplax_precomp_composition;
require open emdash.emdash3_2_native_join_parameter_family;
require open emdash.emdash3_2_native_constant_diagram_exchange;
require open emdash.emdash3_2_native_join_realizer;
require open emdash.emdash3_2_native_join_face_restriction;
require open emdash.emdash3_2_native_recursive_simplex_observations;
require open emdash.emdash3_2_native_sigma_intro_family;
require open emdash.emdash3_2_native_terminal_valued_comparison;
require open emdash.emdash3_2_native_sigma_diagram_total;
require open emdash.emdash3_2_native_negative_diagram_total;
require open emdash.emdash3_2;
require open emdash.emdash3_2_native_join_all_degree_boundary;
require open emdash.emdash3_2_native_join_face_words;
require open emdash.emdash3_2_native_join_actual_index_homs;
require open emdash.emdash3_2_native_join_geometric_face_coherence;
require open emdash.emdash3_2_native_augmented_simplex_faces;
require open emdash.emdash3_2_native_discrete_source_functor_eta;
require open emdash.emdash3_2_native_augmented_simplex_coherence;
require open emdash.emdash3_2_native_simplex_index_composition;

symbol native_augmented_category_composition_path [C : Cat] [p q n : τ Nat_grpd]
 (g : τ (Hom (Op_cat SemiDeltaPlus_cat) n q)) (f : τ (Hom (Op_cat SemiDeltaPlus_cat) q p))
 : τ (@= (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p))
    (native_augmented_simplex_face_func C p n (@comp_fapp0 (Op_cat SemiDeltaPlus_cat) n q p f g))
    (@comp_cat_fapp0 _ _ _ (native_augmented_simplex_face_func C p q f)
      (native_augmented_simplex_face_func C q n g)))
≔ @eq_trans _ _ _ _
    (@eq_ap (FaceCode p n) (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p))
      (native_augmented_simplex_face_func C p n) _ _
      (@eq_sym _ _ _ (@semi_delta_plus_comp_public_path p q n g f)))
    (native_augmented_composition C p q n g f);

symbol native_augmented_category_identity_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C n))
    (native_augmented_simplex_face_func C n n (@id (Op_cat SemiDeltaPlus_cat) n))
    (@id_func (native_augmented_simplex_cat C n)))
≔ native_augmented_identity C n;

symbol geometric_augmented_category_composition_path [C : Cat] [p q n : τ Nat_grpd]
 (g : τ (Hom (Op_cat SemiDeltaPlus_cat) n q)) (f : τ (Hom (Op_cat SemiDeltaPlus_cat) q p))
 : τ (@= (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p))
    (geometric_augmented_simplex_face_func C p n (@comp_fapp0 (Op_cat SemiDeltaPlus_cat) n q p f g))
    (@comp_cat_fapp0 _ _ _ (geometric_augmented_simplex_face_func C p q f)
      (geometric_augmented_simplex_face_func C q n g)))
≔ @eq_trans _ _ _ _
    (@eq_ap (FaceCode p n) (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p))
      (geometric_augmented_simplex_face_func C p n) _ _
      (@eq_sym _ _ _ (@semi_delta_plus_comp_public_path p q n g f)))
    (geometric_augmented_composition C p q n g f);

symbol geometric_augmented_category_identity_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C n))
    (geometric_augmented_simplex_face_func C n n (@id (Op_cat SemiDeltaPlus_cat) n))
    (@id_func (geometric_augmented_simplex_cat C n)))
≔ geometric_augmented_identity C n;
