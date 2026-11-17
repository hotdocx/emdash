/*
  Native nerve construction and laws.
  Audited source: native_positive_join_first_face_conditional.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_terminal_join_keep_type;
require open emdash.emdash3_2_native_simplex_native_face_naturality;
require open emdash.emdash3_2_native_simplex_face_operators;

symbol NativePositiveJoinFirstFaceLaw (n : τ Nat_grpd) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat (native_simplex_positive_coeff (succ n))
      (native_oplax_diagram_coeff (native_positive_join_shape n)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_positive_coeff (succ n))
      (native_oplax_diagram_coeff (native_positive_join_shape (succ n)))
      (native_oplax_diagram_coeff (native_positive_join_shape n))
      (@native_oplax_shape_reindex (native_positive_join_shape n) (native_positive_join_shape (succ n))
        (native_join_tail_inclusion (succ n)))
      (native_positive_join_encoder (succ n)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_positive_coeff (succ n))
      (native_simplex_positive_coeff n) (native_oplax_diagram_coeff (native_positive_join_shape n))
      (native_positive_join_encoder n) (native_simplex_drop_coeff (native_simplex_positive_coeff n)));

symbol native_positive_join_first_face_from_core
 (right_beta : τ (@Pi_grpd (Obj Cat_cat) (λ S : Cat, NativeTerminalJoinRightCoefficientBeta S)))
 (n : τ Nat_grpd) : τ (NativePositiveJoinFirstFaceLaw n)
≔ @eq_trans _ _ _ _
    (@eq_ap (Hom NativeSimplexCoefficientCat
        (native_simplex_step_coeff (native_oplax_diagram_coeff (native_positive_join_shape n)))
        (native_oplax_diagram_coeff (native_positive_join_shape n)))
      (Hom NativeSimplexCoefficientCat (native_simplex_positive_coeff (succ n))
        (native_oplax_diagram_coeff (native_positive_join_shape n)))
      (λ V, @comp_fapp0 NativeSimplexCoefficientCat (native_simplex_positive_coeff (succ n))
        (native_simplex_step_coeff (native_oplax_diagram_coeff (native_positive_join_shape n)))
        (native_oplax_diagram_coeff (native_positive_join_shape n))
        V (@native_simplex_step_transfor (native_simplex_positive_coeff n)
          (native_oplax_diagram_coeff (native_positive_join_shape n)) (native_positive_join_encoder n)))
      _ _ (right_beta (native_positive_join_shape n)))
    (@eq_sym _ _ _ (@native_simplex_drop_coefficient_naturality (native_simplex_positive_coeff n)
      (native_oplax_diagram_coeff (native_positive_join_shape n)) (native_positive_join_encoder n)));
