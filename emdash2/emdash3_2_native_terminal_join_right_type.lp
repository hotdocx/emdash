/*
  Native nerve construction and laws.
  Audited source: native_terminal_join_right_type.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_recursive_admission;
require open emdash.emdash3_2_native_simplex_face_coefficients;
require open emdash.emdash3_2_native_simplex_inverse_skeleton;

symbol NativeTerminalJoinRightCoefficientBeta (S : Cat) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff S)) (native_oplax_diagram_coeff S))
    (@comp_fapp0 NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff S))
      (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_oplax_diagram_coeff S)
      (@native_oplax_shape_reindex S (native_join_cone_cat S) (@join_snd_func Terminal_cat S))
      (native_join_realizer_cart S))
    (native_simplex_drop_coeff (native_oplax_diagram_coeff S));
