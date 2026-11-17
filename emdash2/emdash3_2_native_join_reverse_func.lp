/*
  Native nerve construction and laws.
  Audited source: native_join_reverse_func.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_shape_reindex;
require open emdash.emdash3_2_native_join_pathout_observation;

symbol native_join_reverse_func (S C : Cat)
 : τ (Functor (Functor_oplax_cat (native_join_cone_cat S) C) (native_join_parameter_cat S C))
≔ @comp_cat_fapp0 (Functor_oplax_cat (native_join_cone_cat S) C)
    (native_pointed_diagram_cat (native_join_cone_cat S) C (native_join_apex S))
    (native_join_parameter_cat S C)
    (@native_negative_shape_reindex S (@PathOut_cat (native_join_cone_cat S) (native_join_apex S))
      C (native_join_canonical_pathout S))
    (native_pointed_observe_func (native_join_cone_cat S) C (native_join_apex S));
