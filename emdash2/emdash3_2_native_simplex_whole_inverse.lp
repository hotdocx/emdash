/*
  Native nerve construction and laws.
  Audited source: native_simplex_whole_inverse.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_strict_decoder;
require open emdash.emdash3_2_native_profiled_inverse_core;

// Reuse the actual original inverse maps and laws in the admitted coefficient.
symbol native_simplex_pointwise_inverse_data (C : Cat)
 : τ (@StrictTransfPointwiseOmegaAlong (Op_cat SemiDeltaPlus_cat) Cat_cart
    (geometric_augmented_nerve_func C) (native_augmented_nerve_func C)
    (native_simplex_decode_transf C))
≔ λ n : τ Nat_grpd,
    @omega_equiv_along_intro Cat_cart
      (geometric_augmented_simplex_cat C n) (native_augmented_simplex_cat C n)
      (native_augmented_simplex_decode C n)
      (native_augmented_simplex_encode C n) (native_augmented_simplex_encode C n)
      (@eq_trans _ _ _ _
        (@native_cart_valued_composition_path Cat_cart (@id_func Cat_cart)
          (geometric_augmented_simplex_cat C n) (native_augmented_simplex_cat C n)
          (geometric_augmented_simplex_cat C n)
          (native_augmented_simplex_encode C n) (native_augmented_simplex_decode C n))
        (sigma_Snd (native_augmented_simplex_laws C n)))
      (@eq_trans _ _ _ _
        (@native_cart_valued_composition_path Cat_cart (@id_func Cat_cart)
          (native_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C n)
          (native_augmented_simplex_cat C n)
          (native_augmented_simplex_decode C n) (native_augmented_simplex_encode C n))
        (sigma_Fst (native_augmented_simplex_laws C n)));

symbol native_simplex_inverse_left (C : Cat)
 : τ (@Transf (Op_cat SemiDeltaPlus_cat) Cat_cart
    (native_augmented_nerve_func C) (geometric_augmented_nerve_func C))
≔ @native_profiled_inverse_left (Op_cat SemiDeltaPlus_cat) Cat_cart
    (geometric_augmented_nerve_func C) (native_augmented_nerve_func C)
    (native_simplex_decode_cart C) (native_simplex_pointwise_inverse_data C);
