/*
  Native nerve construction and laws.
  Audited source: native_walking_observer_prefix.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_gray_transformation_graph;
require open emdash.emdash3_2_diagram_evaluation;
require open emdash.emdash3_2_native_arrow_classifier_interface;

symbol nerve_walking_eval_transf (C : Cat)
  : τ (@Transf (Functor_oplax_cat WalkingArrow_cat C) C
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt))
≔ @diagram_oplax_evaluation_transf WalkingArrow_cat C
    walking_arrow_src walking_arrow_tgt walking_arrow_generator;

symbol nerve_walking_eval_lax (C : Cat)
  : τ (@LaxTransfor (Functor_oplax_cat WalkingArrow_cat C) C
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt))
≔ @make_lax_transfor (Functor_oplax_cat WalkingArrow_cat C) C _ _
    (nerve_walking_eval_transf C)
    (@nerve_default_lax_profile (Functor_oplax_cat WalkingArrow_cat C) C _ _
      (nerve_walking_eval_transf C));

symbol nerve_walking_observe_func (C : Cat)
  : τ (Functor (Functor_oplax_cat WalkingArrow_cat C) (@LaxArrow_cat C))
≔ @gray_transf_graph_func (Functor_oplax_cat WalkingArrow_cat C) C
    (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
    (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)
    (nerve_walking_eval_lax C);
