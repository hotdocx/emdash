/*
  Native nerve construction and laws.
  Audited source: native_join_recursive_admission.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_realizer;
require open emdash.emdash3_2_native_const_source_graph_prefix;
require open emdash.emdash3_2_native_recursive_simplex_coefficients;
require open emdash.emdash3_2_arrow_diagram_families;

// Same walking encoder body as the existing cubical reconstruction.
symbol native_join_walking_encode (C : Cat)
 : τ (Functor (LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C))
≔ @transf_arrow_diagram_func (LaxArrow_cat C) C
    (cubical_src_func C) (cubical_tgt_func C) (nerve_native_universal_transf C);

// Cartesian naturality in C is the explicit structural admission boundary.
injective symbol native_join_walking_encoder_cart
 : τ (@StrictTransfor Cat_cart Cat_cart nerve_native_arrow_coeff
     (native_oplax_diagram_coeff WalkingArrow_cat));

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ native_join_walking_encoder_cart)
 ↪ native_join_walking_encode $C;

injective symbol native_join_realizer_cart (S : Cat)
 : τ (@StrictTransfor Cat_cart Cat_cart
     (native_simplex_step_coeff (native_oplax_diagram_coeff S))
     (native_oplax_diagram_coeff (native_join_cone_cat S)));

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ (native_join_realizer_cart $S))
 ↪ native_join_realize_func $S $C;
