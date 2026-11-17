/*
  Native nerve construction and laws.
  Audited source: native_oplax_postcomp_interface.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_walking_cube_maps;
require open emdash.emdash3_2_native_tensor_coordinate_review;

// The complete generic map P is an explicit unresolved input to this
// architecture test. Its final implementation must supply higher action.
symbol nerve_left_curry_from_oplax_postcomp [B C : Cat]
  (P : τ (Functor (Functor_oplax_cat (@GrayTensor_R WalkingArrow_cat B) C)
      (Functor_oplax_cat
        (Functor_oplax_cat WalkingArrow_cat (@GrayTensor_R WalkingArrow_cat B))
        (Functor_oplax_cat WalkingArrow_cat C))))
  : τ (Functor (Functor_oplax_cat (@GrayTensor_R WalkingArrow_cat B) C)
      (Functor_oplax_cat B (Functor_oplax_cat WalkingArrow_cat C)))
≔ @comp_cat_fapp0 _ _ _
    (@oplax_precomp_func B
      (Functor_oplax_cat WalkingArrow_cat (@GrayTensor_R WalkingArrow_cat B))
      (Functor_oplax_cat WalkingArrow_cat C) (nerve_walking_left_coevaluation B)) P;
