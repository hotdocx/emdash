/*
  Native nerve construction and laws.
  Audited source: native_positive_join_first_face_component.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_positive_join_first_face_conditional;
require open emdash.emdash3_2_native_join_face_restriction;

symbol native_coefficient_restriction_component_path [S P : Cat]
 (H : τ (Functor Cat_cart Cat_cart)) (j : τ (Functor S P))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff P))) (C : Cat)
 : τ (@= (Functor (fapp0 H C) (Functor_oplax_cat S C))
    (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
      H (native_oplax_diagram_coeff S)
      (@comp_fapp0 NativeSimplexCoefficientCat H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
        (@native_oplax_shape_reindex S P j) U))
    (@comp_cat_fapp0 (fapp0 H C) (Functor_oplax_cat P C) (Functor_oplax_cat S C)
      (@oplax_precomp_func S P C j)
      (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
        H (native_oplax_diagram_coeff P) U)))
≔ @eq_trans _ _ _ _
    (@functor_composition_path NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
      H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S) (@native_oplax_shape_reindex S P j) U)
    (@eq_ap (Functor (Functor_oplax_cat P C) (Functor_oplax_cat S C))
      (Functor (fapp0 H C) (Functor_oplax_cat S C))
      (λ V, @comp_cat_fapp0 (fapp0 H C) (Functor_oplax_cat P C) (Functor_oplax_cat S C) V
        (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
          H (native_oplax_diagram_coeff P) U))
      _ _ (@native_oplax_shape_component_whole_path S P C j));
