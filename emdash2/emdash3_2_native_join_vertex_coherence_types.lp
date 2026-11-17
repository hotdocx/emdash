/*
  Native nerve construction and laws.
  Audited source: native_join_vertex_coherence_types.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_zero_coefficient;
require open emdash.emdash3_2_native_terminal_join_right_type;

symbol NativeTerminalJoinLeftCoefficientBeta (S : Cat) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff S))
      (native_oplax_diagram_coeff Terminal_cat))
    (@comp_fapp0 NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff S))
      (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat (native_join_cone_cat S) (@join_fst_func Terminal_cat S))
      (native_join_realizer_cart S))
    (@comp_fapp0 NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff S)) (@id_func Cat_cart)
      (native_oplax_diagram_coeff Terminal_cat)
      native_join_zero_encoder_cart (native_simplex_apex_coeff (native_oplax_diagram_coeff S)));

symbol NativeTerminalJoinWalkingUnit : Grpd
≔ @= (Hom NativeSimplexCoefficientCat nerve_native_arrow_coeff
      (native_oplax_diagram_coeff WalkingArrow_cat))
    native_join_walking_encoder_cart
    (@comp_fapp0 NativeSimplexCoefficientCat nerve_native_arrow_coeff
      (native_simplex_step_coeff (native_oplax_diagram_coeff Terminal_cat))
      (native_oplax_diagram_coeff WalkingArrow_cat)
      (native_join_realizer_cart Terminal_cat)
      (@native_simplex_step_transfor (@id_func Cat_cart)
        (native_oplax_diagram_coeff Terminal_cat) native_join_zero_encoder_cart));
