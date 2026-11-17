/*
  Native nerve construction and laws.
  Audited source: native_augmented_level_coefficients.lp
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
require open emdash.emdash3_2_native_simplex_whole_inverse;
require open emdash.emdash3_2_native_profiled_inverse_core;

symbol native_augmented_level_map_func (m : τ Nat_grpd) (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
      (Functor_cart_cat (native_augmented_simplex_cat A m) (native_augmented_simplex_cat B m)))
≔ @nat_elim
    (λ m : τ Nat_grpd, Functor (Functor_cart_cat A B)
      (Functor_cart_cat (native_augmented_simplex_cat A m) (native_augmented_simplex_cat B m)))
    (@Const_func (Functor_cart_cat A B) (Functor_cart_cat Terminal_cat Terminal_cat) (@id_func Terminal_cat))
    (λ n : τ Nat_grpd,
      λ _ : τ (Functor (Functor_cart_cat A B)
        (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n))),
      native_simplex_map_func n A B) m;

symbol native_augmented_level_map [A B : Cat] (m : τ Nat_grpd) (F : τ (Functor A B))
 : τ (Functor (native_augmented_simplex_cat A m) (native_augmented_simplex_cat B m))
≔ @fapp0 _ _ (native_augmented_level_map_func m A B) F;

// Stable functor-valued recursion. Constructor cases recover the exact
// reference; projections use the existing category-valued recursion. No
// unconditional whole-head unfolding or operational equality cast is added.
injective symbol native_augmented_level_coeff (m : τ Nat_grpd)
 : τ (Functor Cat_cart Cat_cart);

rule native_augmented_level_coeff zero ↪ @Const_func Cat_cart Cat_cart Terminal_cat;

rule native_augmented_level_coeff (succ $n) ↪ native_simplex_coeff $n;

rule @fapp0 _ _ (native_augmented_level_coeff $m) $C ↪ native_augmented_simplex_cat $C $m;

rule @fapp1_func _ _ (native_augmented_level_coeff $m) $A $B ↪ native_augmented_level_map_func $m $A $B;

rule @fapp1_fapp0 _ _ (native_augmented_level_coeff $m) $A $B $F ↪ @native_augmented_level_map $A $B $m $F;

symbol geometric_augmented_level_coeff (m : τ Nat_grpd) : τ (Functor Cat_cart Cat_cart)
≔ native_oplax_diagram_coeff (native_augmented_simplex_shape m);

symbol geometric_augmented_level_map_func (m : τ Nat_grpd) (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
      (Functor_cart_cat (geometric_augmented_simplex_cat A m) (geometric_augmented_simplex_cat B m)))
≔ @fapp1_func Cat_cart Cat_cart (geometric_augmented_level_coeff m) A B;

symbol geometric_augmented_level_map [A B : Cat] (m : τ Nat_grpd) (F : τ (Functor A B))
 : τ (Functor (geometric_augmented_simplex_cat A m) (geometric_augmented_simplex_cat B m))
≔ @fapp0 _ _ (geometric_augmented_level_map_func m A B) F;
