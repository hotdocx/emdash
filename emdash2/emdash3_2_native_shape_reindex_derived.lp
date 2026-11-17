/*
  Native nerve construction and laws.
  Audited source: native_shape_reindex_derived.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_diagram_evaluation;

// These are the existing whole exchange computations, in their two profiles.
symbol native_family_double_lax [A B C : Cat] (D : τ (Functor A (Functor_cat B C)))
 : τ (@= (Functor A (Functor_cat B C))
    (@diagram_oplax_family_shape_func B A C (@diagram_family_shape_func A B C D)) D)
≔ @eq_refl _ _;

symbol native_family_double_oplax [A B C : Cat] (D : τ (Functor A (Functor_oplax_cat B C)))
 : τ (@= (Functor A (Functor_oplax_cat B C))
    (@diagram_family_shape_func B A C (@diagram_oplax_family_shape_func A B C D)) D)
≔ @eq_refl _ _;

// Parameter reindexing of the opposite profile is ordinary precomposition.
symbol native_shape_oplax_parameter_path [A K I C : Cat]
 (D : τ (Functor K (Functor_oplax_cat I C))) (F : τ (Functor A K))
 : τ (@= (Functor I (Functor_cat A C))
    (@diagram_oplax_family_shape_func A I C (@comp_cat_fapp0 _ _ _ D F))
    (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A K C F)
      (@diagram_oplax_family_shape_func K I C D)))
≔ @eq_refl _ _;

// Reflection is proof-only and uses both actual whole exchange operations.
symbol native_shape_reflect_oplax [A B C : Cat]
 (D E : τ (Functor A (Functor_oplax_cat B C)))
 (p : τ (@= (Functor B (Functor_cat A C))
    (@diagram_oplax_family_shape_func A B C D) (@diagram_oplax_family_shape_func A B C E)))
 : τ (@= (Functor A (Functor_oplax_cat B C)) D E)
≔ @eq_trans _ _ _ _ (@eq_sym _ _ _ (@native_family_double_oplax A B C D))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor B (Functor_cat A C)) (Functor A (Functor_oplax_cat B C))
        (λ H, @diagram_family_shape_func B A C H) _ _ p)
      (@native_family_double_oplax A B C E));

symbol native_shape_lax_index_path [K A B C : Cat]
 (D : τ (Functor K (Functor_cat B C))) (F : τ (Functor A B))
 : τ (@= (Functor A (Functor_oplax_cat K C))
    (@comp_cat_fapp0 _ _ _ (@diagram_family_shape_func K B C D) F)
    (@diagram_family_shape_func K A C
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) D)))
≔ @native_shape_reflect_oplax A K C
    (@comp_cat_fapp0 _ _ _ (@diagram_family_shape_func K B C D) F)
    (@diagram_family_shape_func K A C
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) D))
    (@eq_trans _ _ _ _
      (@native_shape_oplax_parameter_path A B K C (@diagram_family_shape_func K B C D) F)
      (@eq_trans _ _ _ _
        (@eq_ap (Functor K (Functor_cat B C)) (Functor K (Functor_cat A C))
          (λ H, @comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) H)
          _ _ (@native_family_double_lax K B C D))
        (@eq_sym _ _ _ (@native_family_double_lax K A C
          (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) D)))));
