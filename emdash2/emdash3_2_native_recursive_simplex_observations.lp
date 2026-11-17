/*
  Native nerve construction and laws.
  Audited source: native_recursive_simplex_observations.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_recursive_simplex_coefficients;

// Typed projections of the generic negative total. Its whole base
// projection lands in T(K); object classifiers retain the original K.
symbol native_negative_base_func [K : Cat] (E : τ (Catd K))
  : τ (Functor (fapp0 (native_negative_sigma_coeff K) E) (Op_cat K))
≔ @TotalOp_func (@Sigma_cat (CoAbove2_cat K) (@TotalOp_catd K E)) (CoAbove2_cat K)
    (@Sigma_proj1_func (CoAbove2_cat K) (@TotalOp_catd K E));
