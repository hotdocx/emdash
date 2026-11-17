/*
  Native nerve construction and laws.
  Audited source: native_oplax_coefficient.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_total_duality;
require open emdash.emdash3_2_native_constant_diagram_exchange;

// Structural whole root of the already implemented OddDual Cartesian action.
injective symbol native_odd_cart_coeff : τ (Functor (EvenDual_cat Cat_cart) Cat_cart);

rule @fapp0 _ _ native_odd_cart_coeff $C ↪ OddDual_cat $C;

rule @fapp1_func _ _ native_odd_cart_coeff $A $B ↪ OddDual_cart_func_func $A $B;

rule @fapp1_fapp0 _ _ native_odd_cart_coeff $A $B $F ↪ @OddDual_func $A $B $F;

// Ordinary lax diagram Hom, restricted to Cartesian coefficient parameters.
symbol native_lax_diagram_coeff (I : Cat) : τ (Functor Cat_cart Cat_cart)
≔ @hom_ Cat_cat Cat_cart Cat_cart_include I;

// Two parameter-duality changes cancel: C |-> Odd([Odd(I),Odd(C)]).
symbol native_oplax_diagram_coeff (I : Cat) : τ (Functor Cat_cart Cat_cart)
≔ @comp_cat_fapp0 Cat_cart (EvenDual_cat Cat_cart) Cat_cart native_odd_cart_coeff
    (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart
      (@comp_cat_fapp0 (EvenDual_cat Cat_cart) Cat_cart Cat_cart
        (native_lax_diagram_coeff (OddDual_cat I)) native_odd_cart_coeff));

// The coefficient retains the existing fixed oplax postcomposition functor.
symbol native_oplax_coeff_map_path [I A B : Cat] (F : τ (Functor A B))
  : τ (@= (Functor (Functor_oplax_cat I A) (Functor_oplax_cat I B))
      (@fapp1_fapp0 Cat_cart Cat_cart (native_oplax_diagram_coeff I) A B F)
      (@OddDual_func (Functor_cat (OddDual_cat I) (OddDual_cat A))
        (Functor_cat (OddDual_cat I) (OddDual_cat B))
        (@comp_cat_cov_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat B) (@OddDual_func A B F))))
≔ @eq_refl _ _;

// Proposed structural whole weakening law for the oplax-diagram coefficient.
// Match the canonical terminal weakening only. Recover S and C from the
// encoded target G_S(C)=Odd([Odd(S),Odd(C)]), using the explicit involution;
// do not infer a coefficient functor from its value at one category.
unif_rule
  @comp_prod_fapp1_fapp0 Cat_cat $K Cat_cart Cat_cart
    (Struct_sigma $E $H) (Struct_sigma (@Const_catd $K $C) $H)
    (Struct_sigma
      (@comp_fapp0 (Functor_cat $K Cat_cart) $E (@Const_catd $K Terminal_cat) (@Const_catd $K $C)
        $s (@strict_transfor _ _ _ _ (@Terminal_cart_funcd $K $E)))
      (@id _ $H))
  ≡ @comp_fapp0 (Catd_cat $K0) $HE (@Const_catd $K0 Terminal_cat)
      (@Const_catd $K0 (OddDual_cat (Functor_cat $J $D)))
      $t (@strict_transfor _ _ _ _ (@Terminal_cart_funcd $K0 $HE))
  ↪ [ $K0 ≡ $K; $C ≡ OddDual_cat $D;
      $H ≡ native_oplax_diagram_coeff (OddDual_cat $J);
      $HE ≡ @comp_cat_fapp0 $K Cat_cart Cat_cart $H $E;
      $t ≡ @comp_cat_fapp0 $K $C (Functor_oplax_cat (OddDual_cat $J) $C)
        (native_constant_diagram_exchange (OddDual_cat $J) $C) $s ];
