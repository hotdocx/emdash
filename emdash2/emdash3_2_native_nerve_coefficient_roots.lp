/*
  Native nerve construction and laws.
  Audited source: native_nerve_coefficient_roots.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_coefficient_index_homs;

symbol NativeNerveCartesianFamily_cat : Cat
≔ Functor_cart_cat (Op_cat SemiDeltaPlus_cat) Cat_cart;

injective symbol native_nerve_coefficient_func
 : τ (Functor Cat_cart NativeNerveCartesianFamily_cat);

rule @fapp0 _ _ native_nerve_coefficient_func $C ↪ native_augmented_nerve_func $C;

injective symbol native_nerve_coefficient_hom (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
      (Hom_cat NativeNerveCartesianFamily_cat (native_augmented_nerve_func A) (native_augmented_nerve_func B)));

injective symbol native_nerve_coefficient_map [A B : Cat] (F : τ (Functor A B))
 : τ (@StrictTransfor (Op_cat SemiDeltaPlus_cat) Cat_cart
      (native_augmented_nerve_func A) (native_augmented_nerve_func B));

rule @fapp1_func _ _ native_nerve_coefficient_func $A $B ↪ native_nerve_coefficient_hom $A $B;

rule @fapp1_fapp0 _ _ native_nerve_coefficient_func $A $B $F ↪ @native_nerve_coefficient_map $A $B $F;

rule @fapp0 _ _ (native_nerve_coefficient_hom $A $B) $F ↪ @native_nerve_coefficient_map $A $B $F;

rule @tapp0_fapp0 _ _ _ _ $n
    (@strict_transfor _ _ _ _ (@native_nerve_coefficient_map $A $B $F))
 ↪ @native_augmented_level_map $A $B $n $F;

rule @tapp1_func _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@native_nerve_coefficient_map $A $B $F))
 ↪ @native_coefficient_index_left_hom $A $B $F $n $p;

rule @tapp1_fapp0 _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@native_nerve_coefficient_map $A $B $F)) $f
 ↪ @comp_cat_fapp0 (native_augmented_simplex_cat $A $n) (native_augmented_simplex_cat $A $p) (native_augmented_simplex_cat $B $p)
      (@native_augmented_level_map $A $B $p $F) (@native_augmented_nerve_action $A $n $p $f);

injective symbol geometric_nerve_coefficient_func
 : τ (Functor Cat_cart NativeNerveCartesianFamily_cat);

rule @fapp0 _ _ geometric_nerve_coefficient_func $C ↪ geometric_augmented_nerve_func $C;

injective symbol geometric_nerve_coefficient_hom (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
      (Hom_cat NativeNerveCartesianFamily_cat (geometric_augmented_nerve_func A) (geometric_augmented_nerve_func B)));

injective symbol geometric_nerve_coefficient_map [A B : Cat] (F : τ (Functor A B))
 : τ (@StrictTransfor (Op_cat SemiDeltaPlus_cat) Cat_cart
      (geometric_augmented_nerve_func A) (geometric_augmented_nerve_func B));

rule @fapp1_func _ _ geometric_nerve_coefficient_func $A $B ↪ geometric_nerve_coefficient_hom $A $B;

rule @fapp1_fapp0 _ _ geometric_nerve_coefficient_func $A $B $F ↪ @geometric_nerve_coefficient_map $A $B $F;

rule @fapp0 _ _ (geometric_nerve_coefficient_hom $A $B) $F ↪ @geometric_nerve_coefficient_map $A $B $F;

rule @tapp0_fapp0 _ _ _ _ $n
    (@strict_transfor _ _ _ _ (@geometric_nerve_coefficient_map $A $B $F))
 ↪ @geometric_augmented_level_map $A $B $n $F;

rule @tapp1_func _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@geometric_nerve_coefficient_map $A $B $F))
 ↪ @geometric_coefficient_index_left_hom $A $B $F $n $p;

rule @tapp1_fapp0 _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@geometric_nerve_coefficient_map $A $B $F)) $f
 ↪ @comp_cat_fapp0 (geometric_augmented_simplex_cat $A $n) (geometric_augmented_simplex_cat $A $p) (geometric_augmented_simplex_cat $B $p)
      (@geometric_augmented_level_map $A $B $p $F) (@geometric_augmented_nerve_action $A $n $p $f);
