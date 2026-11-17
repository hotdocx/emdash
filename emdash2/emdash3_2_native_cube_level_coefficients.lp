/*
  Native nerve construction and laws.
  Audited source: native_cube_level_coefficients.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_arrow_coefficient;
require open emdash.emdash3_2_cubical_levels;
require open emdash.emdash3_2_strict_functor_actions;

symbol native_cube_level_map_func (n : τ Nat_grpd) (A B : Cat)
 : τ (Functor (Functor_cart_cat A B) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n)))
≔ @nat_elim
    (λ n : τ Nat_grpd, Functor (Functor_cart_cat A B)
      (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n)))
    (@id_func (Functor_cart_cat A B))
    (λ n : τ Nat_grpd,
      λ H : τ (Functor (Functor_cart_cat A B) (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n))),
      @comp_cat_fapp0 _ _ _
        (@fapp1_func Cat_cart Cat_cart nerve_native_arrow_coeff (CubicalLevel_cat A n) (CubicalLevel_cat B n)) H) n;

symbol native_cube_level_map [A B : Cat] (n : τ Nat_grpd) (F : τ (Functor A B))
 : τ (Functor (CubicalLevel_cat A n) (CubicalLevel_cat B n))
≔ fapp0 (native_cube_level_map_func n A B) F;

// Stable Nat owner: constructor clauses match the literal functor iteration,
// while object/Hom projections use the unchanged production level types.
injective symbol native_cube_level_coeff (n : τ Nat_grpd) : τ (Functor Cat_cart Cat_cart);

rule native_cube_level_coeff zero ↪ @id_func Cat_cart;

rule native_cube_level_coeff (succ $n)
 ↪ @comp_cat_fapp0 Cat_cart Cat_cart Cat_cart nerve_native_arrow_coeff (native_cube_level_coeff $n);

rule @fapp0 _ _ (native_cube_level_coeff $n) $C ↪ CubicalLevel_cat $C $n;

rule @fapp1_func _ _ (native_cube_level_coeff $n) $A $B ↪ native_cube_level_map_func $n $A $B;

rule @fapp1_fapp0 _ _ (native_cube_level_coeff $n) $A $B $F ↪ @native_cube_level_map $A $B $n $F;
