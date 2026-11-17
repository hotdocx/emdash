/*
  Native nerve construction and laws.
  Audited source: native_join_parameter_family.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_cone_extension;
require open emdash.emdash3_2_diagram_evaluation;

symbol native_join_parameter_family [K S C : Cat]
  (F : τ (Functor K C))
  (D : τ (Functor S (@PathOut_cat (Functor_cat K C) F)))
  : τ (Functor K (Functor_oplax_cat (native_join_cone_cat S) C))
≔ @diagram_family_shape_func (native_join_cone_cat S) K C
    (@native_cone_extension S (Functor_cat K C) F D);
