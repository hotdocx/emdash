/*
  Native nerve construction and laws.
  Audited source: native_augmented_simplex_levels.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_empty_diagrams;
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

symbol native_augmented_simplex_cat (C : Cat) (m : τ Nat_grpd) : Cat
≔ @nat_elim (λ _ : τ Nat_grpd, Obj Cat_cat) Terminal_cat
    (λ n : τ Nat_grpd, λ _ : Cat, native_simplex_cat C n) m;

symbol native_augmented_simplex_shape (m : τ Nat_grpd) : Cat
≔ @nat_elim (λ _ : τ Nat_grpd, Obj Cat_cat) native_empty_shape
    (λ n : τ Nat_grpd, λ _ : Cat, native_join_simplex_shape n) m;

symbol geometric_augmented_simplex_cat (C : Cat) (m : τ Nat_grpd) : Cat
≔ Functor_oplax_cat (native_augmented_simplex_shape m) C;

symbol native_augmented_simplex_encode (C : Cat) (m : τ Nat_grpd)
 : τ (Functor (native_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m))
≔ @nat_elim
    (λ m : τ Nat_grpd, Functor (native_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m))
    (native_empty_diagram_encode C)
    (λ n : τ Nat_grpd, λ _ : τ (Functor (native_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C n)),
      native_join_simplex_encode C n) m;

symbol native_augmented_simplex_decode (C : Cat) (m : τ Nat_grpd)
 : τ (Functor (geometric_augmented_simplex_cat C m) (native_augmented_simplex_cat C m))
≔ @nat_elim
    (λ m : τ Nat_grpd, Functor (geometric_augmented_simplex_cat C m) (native_augmented_simplex_cat C m))
    (native_empty_diagram_decode C)
    (λ n : τ Nat_grpd, λ _ : τ (Functor (geometric_augmented_simplex_cat C n) (native_augmented_simplex_cat C n)),
      native_join_simplex_decode C n) m;

symbol NativeAugmentedSimplexBeta (C : Cat) (m : τ Nat_grpd) : Grpd
≔ @= (Functor (native_augmented_simplex_cat C m) (native_augmented_simplex_cat C m))
    (@comp_cat_fapp0 _ _ _ (native_augmented_simplex_decode C m) (native_augmented_simplex_encode C m))
    (@id_func (native_augmented_simplex_cat C m));

symbol NativeAugmentedSimplexEta (C : Cat) (m : τ Nat_grpd) : Grpd
≔ @= (Functor (geometric_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m))
    (@comp_cat_fapp0 _ _ _ (native_augmented_simplex_encode C m) (native_augmented_simplex_decode C m))
    (@id_func (geometric_augmented_simplex_cat C m));

symbol NativeAugmentedSimplexLaws (C : Cat) (m : τ Nat_grpd) : Grpd
≔ Product_grpd (NativeAugmentedSimplexBeta C m) (NativeAugmentedSimplexEta C m);

symbol native_augmented_simplex_laws (C : Cat) (m : τ Nat_grpd)
 : τ (NativeAugmentedSimplexLaws C m)
≔ @nat_elim (λ m : τ Nat_grpd, NativeAugmentedSimplexLaws C m)
    (@Struct_sigma (NativeAugmentedSimplexBeta C zero)
      (λ _ : τ (NativeAugmentedSimplexBeta C zero), NativeAugmentedSimplexEta C zero)
      (native_empty_diagram_beta C) (native_empty_diagram_eta C))
    (λ n : τ Nat_grpd, λ _ : τ (NativeAugmentedSimplexLaws C n), native_simplex_all_laws C n) m;
