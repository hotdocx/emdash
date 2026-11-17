/* Public native nerve interfaces and retained inverse/component data. */
require open emdash.emdash3_2_native_nerve_mvp;
require open emdash.emdash3_2_native_comparison_coefficient_naturality;
require open emdash.emdash3_2_native_cube_nerve_coefficient_component_homs;
require open emdash.emdash3_2_native_cube_indexed_decoder_coefficient_root;
require open emdash.emdash3_2_omega_equiv_composition;
require open emdash.emdash3_2_native_cube_indexed_coefficient_inverse;
require open emdash.emdash3_2_native_nerve_coefficient_component_homs;
require open emdash.emdash3_2_native_indexed_decoder_coefficient_root;
require open emdash.emdash3_2_native_indexed_coefficient_inverse;

assert [C : Cat] (m : τ Nat_grpd)
 (x y : τ (Obj (geometric_augmented_simplex_cat C m))) ⊢
 @fapp1_func _ _
   (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
     (@strict_transfor_underlying _ _ _ _ (native_augmented_decoder_coefficient m))) x y
 ≡ @fapp1_func _ _ (native_augmented_simplex_decode C m) x y;

assertnot [A B : Cat] (m : τ Nat_grpd)
 (H : τ (Functor (Functor_cart_cat A B)
   (Functor_cart_cat (native_augmented_simplex_cat A m) (geometric_augmented_simplex_cat B m)))) ⊢
 native_augmented_encode_coefficient_hom_path A B m
 : τ (@= (Functor (Functor_cart_cat A B)
     (Functor_cart_cat (native_augmented_simplex_cat A m) (geometric_augmented_simplex_cat B m)))
   (@comp_cat_fapp0 _ _ _
     (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
       (native_augmented_simplex_cat A m) (native_augmented_simplex_cat B m) (geometric_augmented_simplex_cat B m)
       (native_augmented_simplex_encode B m)) (native_augmented_level_map_func m A B)) H);

assert [A B : Cat] (F : τ (Functor A B)) (n : τ Nat_grpd) ⊢
 @tapp0_fapp0 (Op_cat SemiCubePlus_cat) Cat_cart _ _ n
   (@strict_transfor _ _ _ _ (@native_cube_nerve_coefficient_map A B F))
 ≡ @native_cube_level_map A B n F;

assert [A B : Cat] (F : τ (Functor A B)) (n : τ Nat_grpd)
 (x y : τ (Obj (CubicalLevel_cat A n))) ⊢
 @fapp1_func _ _
   (@tapp0_fapp0 (Op_cat SemiCubePlus_cat) Cat_cart _ _ n
     (@strict_transfor _ _ _ _ (@native_cube_nerve_coefficient_map A B F))) x y
 ≡ @fapp1_func _ _ (@native_cube_level_map A B n F) x y;

// The higher parameter Hom is Cartesian; an arbitrary lax transformation
// cannot be fed to it as if it had that classifier.
assertnot [A B : Cat] (F G : τ (Functor A B)) (eta : τ (@Transf A B F G)) ⊢
 @fapp1_fapp0 (Functor_cart_cat A B)
   (Hom_cat NativeCubeNerveCartesianFamily_cat (semicubical_nerve_func A) (semicubical_nerve_func B))
   (native_cube_nerve_coefficient_hom A B) F G eta
 : τ (Hom (Hom_cat NativeCubeNerveCartesianFamily_cat (semicubical_nerve_func A) (semicubical_nerve_func B))
     (@native_cube_nerve_coefficient_map A B F) (@native_cube_nerve_coefficient_map A B G));

// Whole Hom observations retain the actual reference functor, not arbitrary H.
assertnot [A B : Cat] (n : τ Nat_grpd)
 (H : τ (Functor (Functor_cart_cat A B)
   (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n)))) ⊢
 native_cube_nerve_coefficient_component_hom_path A B n
 : τ (@= (Functor (Functor_cart_cat A B)
     (Functor_cart_cat (CubicalLevel_cat A n) (CubicalLevel_cat B n)))
     (native_cube_nerve_coefficient_component_hom A B n) H);

// The underlying indexed encoder is literally the retained whole inverse.
assert [C : Cat] ⊢
 @strict_transfor_underlying (Op_cat SemiCubePlus_cat) Cat_cart
    (semicubical_nerve_func C) (geometric_semicubical_nerve_func C)
    (@tapp0_fapp0 Cat_cart NativeCubeNerveCartesianFamily_cat _ _ C native_cube_indexed_encoder_coefficient_transf)
 ≡ native_geometric_inverse_left C;

assert [A B : Cat] (F : τ (Functor A B)) (n : τ Nat_grpd) ⊢
 @tapp0_fapp0 (Op_cat SemiDeltaPlus_cat) Cat_cart _ _ n
   (@strict_transfor _ _ _ _ (@native_nerve_coefficient_map A B F))
 ≡ @native_augmented_level_map A B n F;

assert [A B : Cat] (F : τ (Functor A B)) (n : τ Nat_grpd)
 (x y : τ (Obj (native_augmented_simplex_cat A n))) ⊢
 @fapp1_func _ _
   (@tapp0_fapp0 (Op_cat SemiDeltaPlus_cat) Cat_cart _ _ n
     (@strict_transfor _ _ _ _ (@native_nerve_coefficient_map A B F))) x y
 ≡ @fapp1_func _ _ (@native_augmented_level_map A B n F) x y;

// The higher parameter Hom is Cartesian; an arbitrary lax transformation
// cannot be fed to it as if it had that classifier.
assertnot [A B : Cat] (F G : τ (Functor A B)) (eta : τ (@Transf A B F G)) ⊢
 @fapp1_fapp0 (Functor_cart_cat A B)
   (Hom_cat NativeNerveCartesianFamily_cat (native_augmented_nerve_func A) (native_augmented_nerve_func B))
   (native_nerve_coefficient_hom A B) F G eta
 : τ (Hom (Hom_cat NativeNerveCartesianFamily_cat (native_augmented_nerve_func A) (native_augmented_nerve_func B))
     (@native_nerve_coefficient_map A B F) (@native_nerve_coefficient_map A B G));

// Whole Hom observations retain the actual reference functor, not arbitrary H.
assertnot [A B : Cat] (n : τ Nat_grpd)
 (H : τ (Functor (Functor_cart_cat A B)
   (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n)))) ⊢
 native_nerve_coefficient_component_hom_path A B n
 : τ (@= (Functor (Functor_cart_cat A B)
     (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n)))
     (native_nerve_coefficient_component_hom A B n) H);

// The underlying indexed encoder is literally the retained whole inverse.
assert [C : Cat] ⊢
 @strict_transfor_underlying (Op_cat SemiDeltaPlus_cat) Cat_cart
    (native_augmented_nerve_func C) (geometric_augmented_nerve_func C)
    (@tapp0_fapp0 Cat_cart NativeNerveCartesianFamily_cat _ _ C native_indexed_encoder_coefficient_transf)
 ≡ native_simplex_inverse_left C;
