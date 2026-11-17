/*
  Native nerve construction and laws.
  Audited source: native_join_face_vertex.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_comparison_types;
require open emdash.emdash3_2_native_join_restriction_laws;

symbol native_raw_join_vertex_unit
 : τ (@NativeRawJoinComparison zero zero (@raw_face_keep zero zero raw_face_nil))
≔ @native_join_precompose_comparison NativeSimplexCoefficientCat (@id_func Cat_cart)
    (native_oplax_diagram_coeff Terminal_cat) (native_oplax_diagram_coeff Terminal_cat)
    native_join_zero_encoder_cart _ _ (native_oplax_shape_identity_path Terminal_cat);

symbol native_raw_join_vertex (n : τ Nat_grpd) (e : τ (RawFaceCode zero n))
 : τ (@NativeRawJoinComparison zero n (@raw_face_keep zero n e))
≔ @nat_elim
    (λ n : τ Nat_grpd, @Pi_grpd (RawFaceCode zero n)
      (λ e, @NativeRawJoinComparison zero n (@raw_face_keep zero n e)))
    (λ e : τ (RawFaceCode zero zero),
      @raw_simplex_one_vertex_elim zero (@raw_face_keep zero zero e)
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ zero)), @NativeRawJoinComparison p zero f)
        native_raw_join_vertex_unit)
    (λ k : τ Nat_grpd,
      λ _ : τ (@Pi_grpd (RawFaceCode zero k) (λ e, @NativeRawJoinComparison zero k (@raw_face_keep zero k e))),
      λ e : τ (RawFaceCode zero (succ k)), native_join_first_vertex_path k) n e;
