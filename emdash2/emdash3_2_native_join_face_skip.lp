/*
  Native nerve construction and laws.
  Audited source: native_join_face_skip.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_comparison_types;
require open emdash.emdash3_2_native_join_comparison_pasting;
require open emdash.emdash3_2_native_join_restriction_laws;

symbol native_raw_join_skip [p n : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ n)))
 (previous : τ (@NativeRawJoinComparison p n f))
 : τ (@NativeRawJoinComparison p (succ n) (@raw_face_skip (succ p) (succ n) f))
≔ @eq_trans _ _ _ _
    (@native_join_precompose_comparison NativeSimplexCoefficientCat (native_simplex_coeff (succ n))
      (native_oplax_diagram_coeff (native_join_simplex_shape (succ n)))
      (native_oplax_diagram_coeff (native_join_simplex_shape p)) (native_join_simplex_encoder_coeff (succ n))
      _ _ (@native_oplax_shape_composition_path (native_join_simplex_shape p)
        (native_join_simplex_shape n) (native_join_simplex_shape (succ n))
        (@raw_prefix_simplex_face_shape p n f) (native_join_tail_inclusion n)))
    (@native_join_comparison_paste NativeSimplexCoefficientCat
      (native_simplex_coeff p) (native_simplex_coeff n) (native_simplex_coeff (succ n))
      (native_oplax_diagram_coeff (native_join_simplex_shape p))
      (native_oplax_diagram_coeff (native_join_simplex_shape n))
      (native_oplax_diagram_coeff (native_join_simplex_shape (succ n)))
      (native_join_simplex_encoder_coeff p) (native_join_simplex_encoder_coeff n)
      (native_join_simplex_encoder_coeff (succ n))
      (@raw_prefix_native_simplex_face_coeff p n f) (native_simplex_drop_first_coeff n)
      (@native_oplax_shape_reindex (native_join_simplex_shape p) (native_join_simplex_shape n)
        (@raw_prefix_simplex_face_shape p n f))
      (@native_oplax_shape_reindex (native_join_simplex_shape n) (native_join_simplex_shape (succ n))
        (native_join_tail_inclusion n)) previous (native_join_first_face_path n));
