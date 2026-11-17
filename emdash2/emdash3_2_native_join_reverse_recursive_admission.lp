/*
  Native nerve construction and laws.
  Audited source: native_join_reverse_recursive_admission.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_reverse_readback;
require open emdash.emdash3_2_native_walking_observer_prefix;

injective symbol native_join_walking_observer_cart
 : τ (@StrictTransfor Cat_cart Cat_cart
     (native_oplax_diagram_coeff WalkingArrow_cat) nerve_native_arrow_coeff);

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ native_join_walking_observer_cart)
 ↪ nerve_walking_observe_func $C;

injective symbol native_join_reverse_cart (S : Cat)
 : τ (@StrictTransfor Cat_cart Cat_cart
     (native_oplax_diagram_coeff (native_join_cone_cat S))
     (native_simplex_step_coeff (native_oplax_diagram_coeff S)));

rule @tapp0_fapp0 _ _ _ _ $C
    (@strict_transfor _ _ _ _ (native_join_reverse_cart $S))
 ↪ native_join_reverse_func $S $C;
