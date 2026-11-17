/*
  Native nerve construction and laws.
  Audited source: native_join_whole_source.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_negative_diagram_total;
require open emdash.emdash3_2_sigma_fibre_inclusion;
require open emdash.emdash3_2_native_join_parameter_family;
require open emdash.emdash3_2_cubical_arrow;

symbol native_join_parameter_cat (S C : Cat) : Cat
≔ TotalOp_cat (@Sigma_cat (TotalOp_cat C)
    (@TotalOp_catd (Op_cat C)
      (@native_sigma_diagram_family (Op_cat C) S (@PathOut_cat_func C))));

symbol native_join_arrow_diagram (S C : Cat)
  : τ (Functor (native_join_parameter_cat S C) (Functor_oplax_cat S (LaxArrow_cat C)))
≔ @native_negative_diagram_total (Op_cat C) S (@PathOut_cat_func C);

symbol native_join_apex_func (S C : Cat)
  : τ (Functor (native_join_parameter_cat S C) C)
≔ @TotalOp_func _ (TotalOp_cat C)
    (@Sigma_proj1_func (TotalOp_cat C)
      (@TotalOp_catd (Op_cat C)
        (@native_sigma_diagram_family (Op_cat C) S (@PathOut_cat_func C))));

symbol native_join_arrow_shape (S C : Cat)
  : τ (Functor S (Functor_cat (native_join_parameter_cat S C) (LaxArrow_cat C)))
≔ @diagram_oplax_family_shape_func (native_join_parameter_cat S C) S (LaxArrow_cat C)
    (native_join_arrow_diagram S C);

symbol native_join_target_family (S C : Cat)
  : τ (Functor S (Functor_cat (native_join_parameter_cat S C) C))
≔ @comp_cat_fapp0 _ _ _
    (@comp_cat_cov_func (native_join_parameter_cat S C) (LaxArrow_cat C) C (cubical_tgt_func C))
    (native_join_arrow_shape S C);
