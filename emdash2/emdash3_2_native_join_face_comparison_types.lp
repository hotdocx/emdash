/*
  Native nerve construction and laws.
  Audited source: native_join_face_comparison_types.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_all_degree_boundary;
require open emdash.emdash3_2_native_geometric_simplex_faces;
require open emdash.emdash3_2_native_keep_selected;
require open emdash.emdash3_2_native_simplex_word_cases;

symbol NativeJoinFaceComparison [p n : τ Nat_grpd]
 (j : τ (Functor (native_join_simplex_shape p) (native_join_simplex_shape n)))
 (U : τ (NativeFaceCoeff p n)) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat (native_simplex_coeff n)
      (native_oplax_diagram_coeff (native_join_simplex_shape p)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_coeff n)
      (native_oplax_diagram_coeff (native_join_simplex_shape n))
      (native_oplax_diagram_coeff (native_join_simplex_shape p))
      (@native_oplax_shape_reindex (native_join_simplex_shape p) (native_join_simplex_shape n) j)
      (native_join_simplex_encoder_coeff n))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_coeff n) (native_simplex_coeff p)
      (native_oplax_diagram_coeff (native_join_simplex_shape p)) (native_join_simplex_encoder_coeff p) U);

symbol NativeRawJoinComparison [p n : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ n))) : Grpd
≔ @NativeJoinFaceComparison p n (@raw_prefix_simplex_face_shape p n f)
    (@raw_prefix_native_simplex_face_coeff p n f);
