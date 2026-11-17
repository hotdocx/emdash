/*
  Native nerve construction and laws.
  Audited source: native_join_cone_extension.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_cross_profile;
require open emdash.emdash3_2_dependent_simplex_native_dimensions;

// Preserve the original projection-family head inside the section. The
// ordinary composite pullback is only its externally exposed type.
symbol native_sigma_tautological_reindex [A K : Cat] (E : τ (Catd K))
  (F : τ (Functor A (@Sigma_cat K E)))
  : τ (Obj (@Pi_cat A (@Pullback_catd A (@Sigma_cat K E)
      (@Sigma_proj1_pullback_catd K E E) F)))
≔ @section_pullback_sec A (@Sigma_cat K E) F
    (@Sigma_proj1_pullback_catd K E E)
    (@sigma_functord_sec K E E (@id_funcd K E));

symbol native_cone_branch [S C : Cat] (x : τ (Obj C))
  (D : τ (Functor S (@PathOut_cat C x))) : τ (Functor S C)
≔ @comp_cat_fapp0 S (@PathOut_cat C x) C (@Sigma_proj1_func C (@Rep_catd C x)) D;

symbol native_cone_cross_section [S C : Cat] (x : τ (Obj C))
  (D : τ (Functor S (@PathOut_cat C x)))
  : τ (Obj (@Pi_cat (native_join_cross_base S)
      (@hom_ C (native_join_cross_base S)
        (@comp_cat_fapp0 (native_join_cross_base S) S C (@native_cone_branch S C x D)
          (@Product_projR_func (Op_cat Terminal_cat) S)) x)))
≔ @native_sigma_tautological_reindex (native_join_cross_base S) C (@Rep_catd C x)
    (@comp_cat_fapp0 (native_join_cross_base S) S (@PathOut_cat C x)
      D (@Product_projR_func (Op_cat Terminal_cat) S));

symbol native_cone_cross [S C : Cat] (x : τ (Obj C))
  (D : τ (Functor S (@PathOut_cat C x)))
  : τ (Obj (@Prof_transf_cat C Terminal_cat C S (Terminal_prof Terminal_cat S)
      (@Obj_func C x) (Unit_prof C) (@native_cone_branch S C x D)))
≔ @native_cone_cross_section S C x D;

symbol native_cone_extension [S C : Cat] (x : τ (Obj C))
  (D : τ (Functor S (@PathOut_cat C x)))
  : τ (Functor (native_join_cone_cat S) C)
≔ @join_elim_func Terminal_cat S C (@Obj_func C x)
    (@native_cone_branch S C x D) (@native_cone_cross S C x D);
