/*
  Native nerve construction and laws.
  Audited source: native_simplex_strict_decoder.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_family_hom_comparisons;
require open emdash.emdash3_2_native_profiled_inverse_core;
require open emdash.emdash3_2_native_cart_valued_action_paths;

injective symbol native_simplex_decode_cart (C : Cat)
 : τ (@StrictTransfor (Op_cat SemiDeltaPlus_cat) Cat_cart
      (geometric_augmented_nerve_func C) (native_augmented_nerve_func C));

symbol native_simplex_decode_transf (C : Cat)
 : τ (@Transf (Op_cat SemiDeltaPlus_cat) Cat_cart
      (geometric_augmented_nerve_func C) (native_augmented_nerve_func C))
≔ @strict_transfor _ _ _ _ (native_simplex_decode_cart C);

rule @tapp0_fapp0 _ _ _ _ $n (@strict_transfor _ _ _ _ (native_simplex_decode_cart $C))
 ↪ native_augmented_simplex_decode $C $n;

rule @tapp1_func _ _ _ _ $n $p (@strict_transfor _ _ _ _ (native_simplex_decode_cart $C))
 ↪ @native_simplex_decode_family_right_hom $C $n $p;

// Capped companion of the same pre/right action, as in the cubical owner.
rule @tapp1_fapp0 _ _ _ _ $n $p (@strict_transfor _ _ _ _ (native_simplex_decode_cart $C)) $f
 ↪ @comp_cat_fapp0 (geometric_augmented_simplex_cat $C $n) (geometric_augmented_simplex_cat $C $p)
      (native_augmented_simplex_cat $C $p) (native_augmented_simplex_decode $C $p)
      (@geometric_augmented_nerve_action $C $n $p $f);
