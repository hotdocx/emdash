/*
  Native nerve construction and laws.
  Audited source: native_structural_walking_realization.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_nerve_realization_review;
require open emdash.emdash3_2_arrow_diagram_families;

symbol nerve_walking_realize_func (C : Cat)
  : τ (Functor (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C))
≔ @transf_arrow_diagram_func (@LaxArrow_cat C) C
    (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C);

// Generator observation of that whole comparison is the original transfor,
// not only its value at one native arrow object.
symbol nerve_realize_whole_generator_path (C : Cat)
  : τ (@= (@Transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C))
      (@fapp1_fapp0 WalkingArrow_cat (Functor_cat (@LaxArrow_cat C) C)
        (@diagram_oplax_family_shape_func (@LaxArrow_cat C) WalkingArrow_cat C
          (nerve_walking_realize_func C))
        walking_arrow_src walking_arrow_tgt walking_arrow_generator)
      (nerve_native_universal_transf C))
≔ @eq_refl (@Transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C))
    (nerve_native_universal_transf C);
