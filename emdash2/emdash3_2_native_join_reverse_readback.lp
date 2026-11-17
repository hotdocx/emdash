/*
  Native nerve construction and laws.
  Audited source: native_join_reverse_readback.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_reverse_func;
require open emdash.emdash3_2_native_join_pathout_observation;

symbol native_oplax_shape_component [S P : Cat] (j : τ (Functor S P)) (C : Cat)
 : τ (Functor (Functor_oplax_cat P C) (Functor_oplax_cat S C))
≔ @tapp0_fapp0 Cat_cart Cat_cart (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S) C
    (@strict_transfor Cat_cart Cat_cart _ _ (@native_oplax_shape_reindex S P j));
