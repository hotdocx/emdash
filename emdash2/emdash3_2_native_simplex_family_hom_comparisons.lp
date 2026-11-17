/*
  Native nerve construction and laws.
  Audited source: native_simplex_family_hom_comparisons.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_whole_families;

symbol native_simplex_decode_family_right_hom [C : Cat] (n p : τ Nat_grpd)
 : τ (Functor (Hom_cat (Op_cat SemiDeltaPlus_cat) n p) (Functor_cart_cat (geometric_augmented_simplex_cat C n) (native_augmented_simplex_cat C p)))
≔ @comp_cat_fapp0 _ _ _ (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p) (native_augmented_simplex_cat C p) (native_augmented_simplex_decode C p))
    (@fapp1_func (Op_cat SemiDeltaPlus_cat) Cat_cart (geometric_augmented_nerve_func C) n p);
