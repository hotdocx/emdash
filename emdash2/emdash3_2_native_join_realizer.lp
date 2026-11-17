/*
  Native nerve construction and laws.
  Audited source: native_join_realizer.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_source_apex_view;
require open emdash.emdash3_2_native_const_source_graph_prefix;
require open emdash.emdash3_2_native_postcomposition_laxity;
require open emdash.emdash3_2_native_nerve_realization_review;

// Existing ordinary lax postcomposition and precomposition construct the
// whole S-transformation. Its source is the proved constant apex family.
symbol native_join_cocone_transf (S C : Cat)
  : τ (@Transf S (Functor_cat (native_join_parameter_cat S C) C)
      (@Const_func S (Functor_cat (native_join_parameter_cat S C) C) (native_join_apex_func S C))
      (native_join_target_family S C))
≔ @fapp0 _ _
    (@comp_cat_con_fapp1_func S (Functor_cat (native_join_parameter_cat S C) (LaxArrow_cat C))
      (Functor_cat (native_join_parameter_cat S C) C) (native_join_arrow_shape S C)
      (@comp_cat_cov_func (native_join_parameter_cat S C) (LaxArrow_cat C) C (cubical_src_func C))
      (@comp_cat_cov_func (native_join_parameter_cat S C) (LaxArrow_cat C) C (cubical_tgt_func C)))
    (@nerve_lax_postcomposition_transf (native_join_parameter_cat S C) (LaxArrow_cat C) C
      (cubical_src_func C) (cubical_tgt_func C) (nerve_native_universal_transf C));

symbol native_join_pathout_diagram (S C : Cat)
  : τ (Functor S (@PathOut_cat (Functor_cat (native_join_parameter_cat S C) C)
      (native_join_apex_func S C)))
≔ @native_const_source_pathout_func S (Functor_cat (native_join_parameter_cat S C) C)
    (native_join_apex_func S C) (native_join_target_family S C) (native_join_cocone_transf S C);

symbol native_join_realize_func (S C : Cat)
  : τ (Functor (native_join_parameter_cat S C) (Functor_oplax_cat (native_join_cone_cat S) C))
≔ @native_join_parameter_family (native_join_parameter_cat S C) S C
    (native_join_apex_func S C) (native_join_pathout_diagram S C);
