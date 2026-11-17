/*
  Native nerve construction and laws.
  Audited source: native_join_apex_after_step.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_vertex_core;
require open emdash.emdash3_2_native_simplex_native_face_naturality;

symbol native_join_apex_after_step
 (H : τ (Functor Cat_cart Cat_cart)) (S : Cat)
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff S)))
 : τ (@= (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff Terminal_cat))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat (native_join_cone_cat S) (@join_fst_func Terminal_cat S))
      (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
        (native_simplex_step_coeff (native_oplax_diagram_coeff S))
        (native_oplax_diagram_coeff (native_join_cone_cat S))
        (native_join_realizer_cart S) (@native_simplex_step_transfor H (native_oplax_diagram_coeff S) U)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (@id_func Cat_cart) (native_oplax_diagram_coeff Terminal_cat)
      native_join_zero_encoder_cart (native_simplex_apex_coeff H)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Hom NativeSimplexCoefficientCat
        (native_simplex_step_coeff (native_oplax_diagram_coeff S)) (native_oplax_diagram_coeff Terminal_cat))
      (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H) (native_oplax_diagram_coeff Terminal_cat))
      (λ V, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
        (native_simplex_step_coeff (native_oplax_diagram_coeff S)) (native_oplax_diagram_coeff Terminal_cat)
        V (@native_simplex_step_transfor H (native_oplax_diagram_coeff S) U))
      _ _ (native_terminal_join_left_coefficient_beta S))
    (@eq_ap (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H) (@id_func Cat_cart))
      (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H) (native_oplax_diagram_coeff Terminal_cat))
      (λ V, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
        (@id_func Cat_cart) (native_oplax_diagram_coeff Terminal_cat) native_join_zero_encoder_cart V)
      _ _ (@eq_sym _ _ _ (@native_simplex_apex_coefficient_naturality H (native_oplax_diagram_coeff S) U)));
