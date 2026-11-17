/*
  Native nerve construction and laws.
  Audited source: native_negative_diagram_total.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_dual_coefficient;
require open emdash.emdash3_2_native_sigma_diagram_total;

symbol native_negative_diagram_total [K : Cat] (S : Cat) (E : τ (Catd K))
  : τ (Functor
      (TotalOp_cat (@Sigma_cat (CoAbove2_cat K)
        (@TotalOp_catd K (@native_sigma_diagram_family K S E))))
      (Functor_oplax_cat S
        (TotalOp_cat (@Sigma_cat (CoAbove2_cat K) (@TotalOp_catd K E)))))
≔ @comp_cat_fapp0 _ _ _
    (native_oplax_total_dual (TotalOp_cat S)
      (@Sigma_cat (CoAbove2_cat K) (@TotalOp_catd K E)))
    (@TotalOp_func _ _
      (@comp_cat_fapp0 _ _ _
        (@native_sigma_diagram_total (CoAbove2_cat K) (TotalOp_cat S) (@TotalOp_catd K E))
        (@sigma_map_func (CoAbove2_cat K)
          (@TotalOp_catd K (@native_sigma_diagram_family K S E))
          (@native_sigma_diagram_family (CoAbove2_cat K) (TotalOp_cat S) (@TotalOp_catd K E))
          (@strict_transfor _ _ _ _ (@native_oplax_total_dual_family K S E)))));
