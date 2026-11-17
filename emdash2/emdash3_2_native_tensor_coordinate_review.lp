/*
  Native nerve construction and laws.
  Audited source: native_tensor_coordinate_review.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_walking_observer_prefix;
require open emdash.emdash3_2_gray_walking_square;

// Walking-first coevaluation from the current mixed exchange. The public
// strict default eliminates all legacy strict-object admission premises.
symbol nerve_walking_left_coevaluation (B : Cat)
  : τ (Functor B
      (Functor_oplax_cat WalkingArrow_cat (@GrayTensor_R WalkingArrow_cat B)))
≔ @diagram_family_shape_func WalkingArrow_cat B (@GrayTensor_R WalkingArrow_cat B)
    (@comp_cat_fapp0 WalkingArrow_cat
      (@GrayHom_lax B (@GrayTensor_R WalkingArrow_cat B))
      (Functor_cat B (@GrayTensor_R WalkingArrow_cat B))
      (@grayhom_lax_include_func B (@GrayTensor_R WalkingArrow_cat B))
      (@gray_coevaluation_R_func WalkingArrow_cat B));
