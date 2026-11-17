/*
  Native nerve construction and laws.
  Audited source: native_generic_left_maps.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_reverse_geometric_maps;

symbol nerve_left_coevaluation_func (I B : Cat)
 : τ (Functor B (Functor_oplax_cat I (GrayTensor_R I B)))
≔ @diagram_family_shape_func I B (GrayTensor_R I B)
    (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func B (GrayTensor_R I B))
      (gray_coevaluation_R_func I B));

symbol nerve_left_curry_func (I B C : Cat)
 : τ (Functor (Functor_oplax_cat (GrayTensor_R I B) C)
       (Functor_oplax_cat B (Functor_oplax_cat I C)))
≔ @comp_cat_fapp0 _ _ _
    (@oplax_precomp_func B (Functor_oplax_cat I (GrayTensor_R I B))
      (Functor_oplax_cat I C) (nerve_left_coevaluation_func I B))
    (nerve_oplax_postcomposition_func I (GrayTensor_R I B) C);

symbol nerve_left_coordinate_diagram [I B : Cat] (b : τ (Obj B))
 : τ (Functor I (GrayTensor_R I B))
≔ @OddDual_func (OddDual_cat I) (OddDual_cat (GrayTensor_R I B))
    (@fapp0 _ _ (nerve_left_coevaluation_func I B) b);
