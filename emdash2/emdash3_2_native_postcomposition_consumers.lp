/*
  Native nerve construction and laws.
  Audited source: native_postcomposition_consumers.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_postcomposition_laxity;
require open emdash.emdash3_2_native_oplax_postcomp_interface;

// The actual opposite-profile whole owner supplies the previously missing
// argument. This is a derived forward map, not an inverse declaration.
symbol nerve_walking_left_curry_func (B C : Cat)
  : τ (Functor (Functor_oplax_cat (@GrayTensor_R WalkingArrow_cat B) C)
      (Functor_oplax_cat B (Functor_oplax_cat WalkingArrow_cat C)))
≔ @nerve_left_curry_from_oplax_postcomp B C
    (nerve_oplax_postcomposition_func WalkingArrow_cat (@GrayTensor_R WalkingArrow_cat B) C);
