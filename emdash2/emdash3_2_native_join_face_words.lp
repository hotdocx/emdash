/*
  Native nerve construction and laws.
  Audited source: native_join_face_words.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_vertex;
require open emdash.emdash3_2_native_join_face_skip;
require open emdash.emdash3_2_native_join_face_keep;

symbol native_raw_join_comparison [p n : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ n))) : τ (@NativeRawJoinComparison p n f)
≔ @raw_simplex_positive_ind
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ n)),
      @NativeRawJoinComparison p n f)
    native_raw_join_vertex
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ n)),
      λ previous : τ (@NativeRawJoinComparison p n f), @native_raw_join_skip p n f previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ n)),
      λ previous : τ (@NativeRawJoinComparison p n f),
        native_join_keep_face_comparison p n (@raw_prefix_simplex_face_shape p n f)
          (@raw_prefix_native_simplex_face_coeff p n f) previous) p n f;

symbol native_join_face_comparison [p n : τ Nat_grpd]
 (f : τ (FaceCode (succ p) (succ n)))
 : τ (@NativeJoinFaceComparison p n (@geometric_simplex_face_shape p n f) (@native_simplex_face_coeff p n f))
≔ @native_raw_join_comparison p n
    (@raw_simplex_reverse (succ p) (succ n) (@face_code_raw (succ p) (succ n) f));
