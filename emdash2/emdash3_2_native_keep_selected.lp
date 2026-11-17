/*
  Native nerve construction and laws.
  Audited source: native_keep_selected.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_keep_conditional;
require open emdash.emdash3_2_native_positive_join_first_face_component;
require open emdash.emdash3_2_native_terminal_join_keep_core;

symbol native_join_keep_comparison_path [S P : Cat] (j : τ (Functor S P))
 (H J : τ (Functor Cat_cart Cat_cart))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff P)))
 (V : τ (@StrictTransfor Cat_cart Cat_cart J (native_oplax_diagram_coeff S)))
 (W : τ (@StrictTransfor Cat_cart Cat_cart H J))
 (previous : τ (@= (Hom NativeSimplexCoefficientCat H (native_oplax_diagram_coeff S))
    (@comp_fapp0 NativeSimplexCoefficientCat H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
      (@native_oplax_shape_reindex S P j) U)
    (@comp_fapp0 NativeSimplexCoefficientCat H J (native_oplax_diagram_coeff S) V W)))
 : τ (@NativeJoinLiftedComparison S P j H J U V W)
≔ @native_join_keep_comparison_from_core S P j (@native_terminal_join_keep_coefficient_coherence S P j)
    H J U V W previous;
