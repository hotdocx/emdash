/*
  Native nerve construction and laws.
  Audited source: native_join_recursive_controls.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_recursive_encoder;
require open emdash.emdash3_2_native_recursive_simplex_observations;

// A generic strict-transfor observation, before canonical components reduce.
symbol native_coefficient_naturality_path [A B : Cat]
 (H J : τ (Functor A B)) (U : τ (@StrictTransfor A B H J))
 [x y : τ (Obj A)] (p : τ (Hom A x y))
 : τ (@= (Hom B (fapp0 H x) (fapp0 J y))
     (@comp_fapp0 B (fapp0 H x) (fapp0 J x) (fapp0 J y)
       (@fapp1_fapp0 A B J x y p) (@tapp0_fapp0 A B H J x (@strict_transfor A B H J U)))
     (@comp_fapp0 B (fapp0 H x) (fapp0 H y) (fapp0 J y)
       (@tapp0_fapp0 A B H J y (@strict_transfor A B H J U)) (@fapp1_fapp0 A B H x y p)))
≔ @eq_refl _ _;
