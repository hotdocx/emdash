/*
  Native nerve construction and laws.
  Audited source: native_terminal_join_universality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_inverse_skeleton;
require open emdash.emdash3_2_join_mapping_recursion;
require open emdash.emdash3_2_join_cross_compatibility;
require open emdash.emdash3_2_native_join_recursive_decoder;

// Coherent coefficient form of the already selected walking classification.
constant symbol native_walking_coefficient_beta
 : τ (NativeSimplexCoefficientBeta zero);

constant symbol native_walking_coefficient_eta
 : τ (NativeSimplexCoefficientEta zero);

// Generic terminal join/coslice universality, for arbitrary strict omega S.
constant symbol native_terminal_join_coefficient_beta (S : Cat)
 : τ (NativeTerminalJoinBeta S);

constant symbol native_terminal_join_coefficient_eta (S : Cat)
 : τ (NativeTerminalJoinEta S);

symbol native_walking_coefficient_laws : τ (NativeSimplexCoefficientLaws zero)
≔ @Struct_sigma (NativeSimplexCoefficientBeta zero)
    (λ _ : τ (NativeSimplexCoefficientBeta zero), NativeSimplexCoefficientEta zero)
    native_walking_coefficient_beta native_walking_coefficient_eta;

symbol native_terminal_join_coefficient_laws (S : Cat) : τ (NativeTerminalJoinLaws S)
≔ @Struct_sigma (NativeTerminalJoinBeta S)
    (λ _ : τ (NativeTerminalJoinBeta S), NativeTerminalJoinEta S)
    (native_terminal_join_coefficient_beta S) (native_terminal_join_coefficient_eta S);

// The recursive result is derived from those generic core laws.
symbol native_positive_simplex_iso (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (native_simplex_cat C (succ n))
       (Functor_oplax_cat (native_positive_join_shape n) C))
≔ native_simplex_positive_iso_from_core native_walking_coefficient_laws
    native_terminal_join_coefficient_laws C n;
