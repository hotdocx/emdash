/*
  Native nerve construction and laws.
  Audited source: native_terminal_join_keep_type.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_terminal_join_right_type;

symbol NativeTerminalJoinKeepCoefficientLaw [S P : Cat] (j : τ (Functor S P)) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff P))
      (native_oplax_diagram_coeff (native_join_cone_cat S)))
    (@comp_fapp0 NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff P))
      (native_oplax_diagram_coeff (native_join_cone_cat P))
      (native_oplax_diagram_coeff (native_join_cone_cat S))
      (@native_oplax_shape_reindex (native_join_cone_cat S) (native_join_cone_cat P)
        (@join_map_func Terminal_cat S Terminal_cat P (@id_func Terminal_cat) j))
      (native_join_realizer_cart P))
    (@comp_fapp0 NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff P))
      (native_simplex_step_coeff (native_oplax_diagram_coeff S))
      (native_oplax_diagram_coeff (native_join_cone_cat S))
      (native_join_realizer_cart S)
      (@native_simplex_step_transfor (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
        (@native_oplax_shape_reindex S P j)));
