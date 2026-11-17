/*
  Native nerve construction and laws.
  Audited source: native_profiled_inverse_core.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_strict_pointwise_equivalences;

symbol native_profiled_inverse_left [A B : Cat] [F G : τ (Functor A B)]
 (U : τ (@StrictTransfor A B F G))
 (u : τ (@StrictTransfPointwiseOmegaAlong A B F G (@strict_transfor A B F G U)))
 : τ (@Transf A B G F)
≔ @strict_transf_pointwise_left_inverse A B F G (@strict_transfor A B F G U) u;

symbol native_profiled_inverse_right [A B : Cat] [F G : τ (Functor A B)]
 (U : τ (@StrictTransfor A B F G))
 (u : τ (@StrictTransfPointwiseOmegaAlong A B F G (@strict_transfor A B F G U)))
 : τ (@Transf A B G F)
≔ @strict_transf_pointwise_right_inverse A B F G (@strict_transfor A B F G U) u;

symbol native_profiled_inverse_left_law [A B : Cat] [F G : τ (Functor A B)]
 (U : τ (@StrictTransfor A B F G))
 (u : τ (@StrictTransfPointwiseOmegaAlong A B F G (@strict_transfor A B F G U)))
 : τ (@= (@Transf A B F F)
    (@comp_fapp0 (Functor_cat A B) F G F
      (@native_profiled_inverse_left A B F G U u) (@strict_transfor A B F G U))
    (@id (Functor_cat A B) F))
≔ @strict_transf_pointwise_left_law A B F G (@strict_transfor A B F G U) u;

symbol native_profiled_inverse_right_law [A B : Cat] [F G : τ (Functor A B)]
 (U : τ (@StrictTransfor A B F G))
 (u : τ (@StrictTransfPointwiseOmegaAlong A B F G (@strict_transfor A B F G U)))
 : τ (@= (@Transf A B G G)
    (@comp_fapp0 (Functor_cat A B) G F G
      (@strict_transfor A B F G U) (@native_profiled_inverse_right A B F G U u))
    (@id (Functor_cat A B) G))
≔ @strict_transf_pointwise_right_law A B F G (@strict_transfor A B F G U) u;
