/*
  Native nerve construction and laws.
  Audited source: native_cube_nerve_coefficient_roots.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_coefficient_index_homs;

symbol NativeCubeNerveCartesianFamily_cat : Cat
≔ Functor_cart_cat (Op_cat SemiCubePlus_cat) Cat_cart;

injective symbol native_cube_nerve_coefficient_func
 : τ (Functor Cat_cart NativeCubeNerveCartesianFamily_cat);

rule @fapp0 _ _ native_cube_nerve_coefficient_func $C ↪ semicubical_nerve_func $C;

injective symbol native_cube_nerve_coefficient_hom (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
      (Hom_cat NativeCubeNerveCartesianFamily_cat (semicubical_nerve_func A) (semicubical_nerve_func B)));

injective symbol native_cube_nerve_coefficient_map [A B : Cat] (F : τ (Functor A B))
 : τ (@StrictTransfor (Op_cat SemiCubePlus_cat) Cat_cart
      (semicubical_nerve_func A) (semicubical_nerve_func B));

rule @fapp1_func _ _ native_cube_nerve_coefficient_func $A $B ↪ native_cube_nerve_coefficient_hom $A $B;

rule @fapp1_fapp0 _ _ native_cube_nerve_coefficient_func $A $B $F ↪ @native_cube_nerve_coefficient_map $A $B $F;

rule @fapp0 _ _ (native_cube_nerve_coefficient_hom $A $B) $F ↪ @native_cube_nerve_coefficient_map $A $B $F;

rule @tapp0_fapp0 _ _ _ _ $n
    (@strict_transfor _ _ _ _ (@native_cube_nerve_coefficient_map $A $B $F))
 ↪ @native_cube_level_map $A $B $n $F;

rule @tapp1_func _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@native_cube_nerve_coefficient_map $A $B $F))
 ↪ @native_cube_coefficient_index_left_hom $A $B $F $n $p;

rule @tapp1_fapp0 _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@native_cube_nerve_coefficient_map $A $B $F)) $f
 ↪ @comp_cat_fapp0 (CubicalLevel_cat $A $n) (CubicalLevel_cat $A $p) (CubicalLevel_cat $B $p)
      (@native_cube_level_map $A $B $p $F) (@semicubical_nerve_action_func $A $n $p $f);

injective symbol geometric_cube_nerve_coefficient_func
 : τ (Functor Cat_cart NativeCubeNerveCartesianFamily_cat);

rule @fapp0 _ _ geometric_cube_nerve_coefficient_func $C ↪ geometric_semicubical_nerve_func $C;

injective symbol geometric_cube_nerve_coefficient_hom (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
      (Hom_cat NativeCubeNerveCartesianFamily_cat (geometric_semicubical_nerve_func A) (geometric_semicubical_nerve_func B)));

injective symbol geometric_cube_nerve_coefficient_map [A B : Cat] (F : τ (Functor A B))
 : τ (@StrictTransfor (Op_cat SemiCubePlus_cat) Cat_cart
      (geometric_semicubical_nerve_func A) (geometric_semicubical_nerve_func B));

rule @fapp1_func _ _ geometric_cube_nerve_coefficient_func $A $B ↪ geometric_cube_nerve_coefficient_hom $A $B;

rule @fapp1_fapp0 _ _ geometric_cube_nerve_coefficient_func $A $B $F ↪ @geometric_cube_nerve_coefficient_map $A $B $F;

rule @fapp0 _ _ (geometric_cube_nerve_coefficient_hom $A $B) $F ↪ @geometric_cube_nerve_coefficient_map $A $B $F;

rule @tapp0_fapp0 _ _ _ _ $n
    (@strict_transfor _ _ _ _ (@geometric_cube_nerve_coefficient_map $A $B $F))
 ↪ @geometric_cube_level_map $A $B $n $F;

rule @tapp1_func _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@geometric_cube_nerve_coefficient_map $A $B $F))
 ↪ @geometric_cube_coefficient_index_left_hom $A $B $F $n $p;

rule @tapp1_fapp0 _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@geometric_cube_nerve_coefficient_map $A $B $F)) $f
 ↪ @comp_cat_fapp0 (nerve_geometric_cube_cat $A $n) (nerve_geometric_cube_cat $A $p) (nerve_geometric_cube_cat $B $p)
      (@geometric_cube_level_map $A $B $p $F) (@geometric_semicubical_nerve_action $A $n $p $f);
