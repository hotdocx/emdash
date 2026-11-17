/*
  Native nerve construction and laws.
  Audited source: native_keep_conditional.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_terminal_join_keep_type;
require open emdash.emdash3_2_strict_functor_actions;

symbol NativeJoinLiftedComparison [S P : Cat] (j : τ (Functor S P))
 (H J : τ (Functor Cat_cart Cat_cart))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff P)))
 (V : τ (@StrictTransfor Cat_cart Cat_cart J (native_oplax_diagram_coeff S)))
 (W : τ (@StrictTransfor Cat_cart Cat_cart H J)) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat S)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat P))
      (native_oplax_diagram_coeff (native_join_cone_cat S))
      (@native_oplax_shape_reindex (native_join_cone_cat S) (native_join_cone_cat P)
        (@join_map_func Terminal_cat S Terminal_cat P (@id_func Terminal_cat) j))
      (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
        (native_simplex_step_coeff (native_oplax_diagram_coeff P))
        (native_oplax_diagram_coeff (native_join_cone_cat P))
        (native_join_realizer_cart P) (@native_simplex_step_transfor H (native_oplax_diagram_coeff P) U)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H) (native_simplex_step_coeff J)
      (native_oplax_diagram_coeff (native_join_cone_cat S))
      (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff J)
        (native_simplex_step_coeff (native_oplax_diagram_coeff S))
        (native_oplax_diagram_coeff (native_join_cone_cat S))
        (native_join_realizer_cart S) (@native_simplex_step_transfor J (native_oplax_diagram_coeff S) V))
      (@native_simplex_step_transfor H J W));

symbol native_join_keep_comparison_from_core [S P : Cat] (j : τ (Functor S P))
 (keep : τ (@NativeTerminalJoinKeepCoefficientLaw S P j))
 (H J : τ (Functor Cat_cart Cat_cart))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff P)))
 (V : τ (@StrictTransfor Cat_cart Cat_cart J (native_oplax_diagram_coeff S)))
 (W : τ (@StrictTransfor Cat_cart Cat_cart H J))
 (previous : τ (@= (Hom NativeSimplexCoefficientCat H (native_oplax_diagram_coeff S))
    (@comp_fapp0 NativeSimplexCoefficientCat H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
      (@native_oplax_shape_reindex S P j) U)
    (@comp_fapp0 NativeSimplexCoefficientCat H J (native_oplax_diagram_coeff S) V W)))
 : τ (@NativeJoinLiftedComparison S P j H J U V W)
≔ @eq_trans _ _ _ _
    (@eq_ap (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff (native_oplax_diagram_coeff P))
        (native_oplax_diagram_coeff (native_join_cone_cat S)))
      (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
        (native_oplax_diagram_coeff (native_join_cone_cat S)))
      (λ T, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
        (native_simplex_step_coeff (native_oplax_diagram_coeff P))
        (native_oplax_diagram_coeff (native_join_cone_cat S)) T
        (@native_simplex_step_transfor H (native_oplax_diagram_coeff P) U)) _ _ keep)
    (@eq_trans _ _ _ _
      (@eq_ap (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
          (native_simplex_step_coeff (native_oplax_diagram_coeff S)))
        (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
          (native_oplax_diagram_coeff (native_join_cone_cat S)))
        (λ T, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
          (native_simplex_step_coeff (native_oplax_diagram_coeff S))
          (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_join_realizer_cart S) T)
        _ _ (@eq_sym _ _ _ (@functor_composition_path NativeSimplexCoefficientCat NativeSimplexCoefficientCat
          native_simplex_step_operator H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
          (@native_oplax_shape_reindex S P j) U)))
      (@eq_trans _ _ _ _
        (@eq_ap (Hom NativeSimplexCoefficientCat H (native_oplax_diagram_coeff S))
          (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
            (native_oplax_diagram_coeff (native_join_cone_cat S)))
          (λ T, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
            (native_simplex_step_coeff (native_oplax_diagram_coeff S))
            (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_join_realizer_cart S)
            (@native_simplex_step_transfor H (native_oplax_diagram_coeff S) T)) _ _ previous)
        (@eq_ap (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
            (native_simplex_step_coeff (native_oplax_diagram_coeff S)))
          (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
            (native_oplax_diagram_coeff (native_join_cone_cat S)))
          (λ T, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
            (native_simplex_step_coeff (native_oplax_diagram_coeff S))
            (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_join_realizer_cart S) T)
          _ _ (@functor_composition_path NativeSimplexCoefficientCat NativeSimplexCoefficientCat
            native_simplex_step_operator H J (native_oplax_diagram_coeff S) V W))));
