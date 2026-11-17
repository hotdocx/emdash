/*
  Native nerve construction and laws.
  Audited source: native_join_all_degree_boundary.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_walking_endpoint_paths;
require open emdash.emdash3_2_native_positive_join_first_face;

symbol native_join_simplex_encoder_coeff (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_coeff n)
      (native_oplax_diagram_coeff (native_join_simplex_shape n)))
≔ @nat_elim
    (λ k : τ Nat_grpd, @StrictTransfor Cat_cart Cat_cart (native_simplex_coeff k)
      (native_oplax_diagram_coeff (native_join_simplex_shape k)))
    native_join_zero_encoder_cart
    (λ k : τ Nat_grpd, λ _ : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_coeff k)
      (native_oplax_diagram_coeff (native_join_simplex_shape k))), native_positive_join_encoder k) n;

// This comparison is derived by Nat cases, rather than redefining old maps.
symbol native_join_encoder_coefficient_component_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape n) C))
    (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
      (native_simplex_coeff n) (native_oplax_diagram_coeff (native_join_simplex_shape n))
      (native_join_simplex_encoder_coeff n)) (native_join_simplex_encode C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, @= (Functor (native_simplex_cat C k) (Functor_oplax_cat (native_join_simplex_shape k) C))
      (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
        (native_simplex_coeff k) (native_oplax_diagram_coeff (native_join_simplex_shape k))
        (native_join_simplex_encoder_coeff k)) (native_join_simplex_encode C k))
    (@eq_refl _ _)
    (λ k : τ Nat_grpd, λ _ : τ (@= (Functor (native_simplex_cat C k) (Functor_oplax_cat (native_join_simplex_shape k) C))
      (@fapp1_fapp0 NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
        (native_simplex_coeff k) (native_oplax_diagram_coeff (native_join_simplex_shape k))
        (native_join_simplex_encoder_coeff k)) (native_join_simplex_encode C k)), @eq_refl _ _) n;

symbol NativeJoinFirstFaceLaw (n : τ Nat_grpd) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat (native_simplex_coeff (succ n))
      (native_oplax_diagram_coeff (native_join_simplex_shape n)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_coeff (succ n))
      (native_oplax_diagram_coeff (native_join_simplex_shape (succ n)))
      (native_oplax_diagram_coeff (native_join_simplex_shape n))
      (@native_oplax_shape_reindex (native_join_simplex_shape n) (native_join_simplex_shape (succ n))
        (native_join_tail_inclusion n)) (native_join_simplex_encoder_coeff (succ n)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_coeff (succ n)) (native_simplex_coeff n)
      (native_oplax_diagram_coeff (native_join_simplex_shape n))
      (native_join_simplex_encoder_coeff n) (native_simplex_drop_first_coeff n));

symbol native_join_first_face_path (n : τ Nat_grpd) : τ (NativeJoinFirstFaceLaw n)
≔ @nat_elim (λ k : τ Nat_grpd, NativeJoinFirstFaceLaw k)
    native_join_walking_target_path
    (λ k : τ Nat_grpd, λ _ : τ (NativeJoinFirstFaceLaw k), native_positive_join_first_face_path k) n;

symbol NativeJoinFirstVertexLaw (n : τ Nat_grpd) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat (native_simplex_coeff (succ n)) (native_oplax_diagram_coeff Terminal_cat))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_coeff (succ n))
      (native_oplax_diagram_coeff (native_join_simplex_shape (succ n))) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat (native_join_simplex_shape (succ n)) (native_join_apex_inclusion n))
      (native_join_simplex_encoder_coeff (succ n)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_coeff (succ n)) (@id_func Cat_cart)
      (native_oplax_diagram_coeff Terminal_cat) native_join_zero_encoder_cart (native_simplex_first_vertex_coeff n));

symbol native_join_first_vertex_path (n : τ Nat_grpd) : τ (NativeJoinFirstVertexLaw n)
≔ @nat_elim (λ k : τ Nat_grpd, NativeJoinFirstVertexLaw k)
    native_join_walking_source_path
    (λ k : τ Nat_grpd, λ _ : τ (NativeJoinFirstVertexLaw k),
      native_join_apex_after_step (native_simplex_positive_coeff k)
        (native_positive_join_shape k) (native_positive_join_encoder k)) n;
