/*
  Native nerve construction and laws.
  Audited source: native_oplax_shape_reindex.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_pointed_section;
require open emdash.emdash3_2_native_recursive_simplex_coefficients;

symbol native_oplax_shape_raw (S : Cat)
 : τ (Functor (EvenDual_cat Cat_cart) Cat_cart)
≔ @comp_cat_fapp0 (EvenDual_cat Cat_cart) Cat_cart Cat_cart
    (native_lax_diagram_coeff (OddDual_cat S)) native_odd_cart_coeff;

symbol native_oplax_shape_raw_map [S P : Cat] (j : τ (Functor S P))
 : τ (@StrictTransfor (EvenDual_cat Cat_cart) Cat_cart
     (native_oplax_shape_raw P) (native_oplax_shape_raw S))
≔ @fapp1_fapp0 (Functor_cart_cat Cat_cart Cat_cart)
    (Functor_cart_cat (EvenDual_cat Cat_cart) Cat_cart)
    (@comp_cat_con_cart_func (EvenDual_cat Cat_cart) Cat_cart Cat_cart native_odd_cart_coeff)
    (native_lax_diagram_coeff (OddDual_cat P)) (native_lax_diagram_coeff (OddDual_cat S))
    (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat P) (OddDual_cat S)
      (@OddDual_func S P j));

symbol native_oplax_shape_reindex [S P : Cat] (j : τ (Functor S P))
 : τ (@StrictTransfor Cat_cart Cat_cart (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S))
≔ @fapp1_fapp0 (Functor_cart_cat Cat_cart (EvenDual_cat Cat_cart))
    (Functor_cart_cat Cat_cart Cat_cart)
    (@comp_cat_cov_cart_func Cat_cart (EvenDual_cat Cat_cart) Cat_cart native_odd_cart_coeff)
    (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw P))
    (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw S))
    (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw P) (native_oplax_shape_raw S)
      (@native_oplax_shape_raw_map S P j));

// Act on the admitted whole coefficient map through the existing step.
symbol native_negative_shape_reindex [S P : Cat] (C : Cat) (j : τ (Functor S P))
 : τ (Functor (native_join_parameter_cat P C) (native_join_parameter_cat S C))
≔ @tapp0_fapp0 Cat_cart Cat_cart _ _ C
    (@strict_transfor _ _ _ _
      (@native_simplex_step_transfor (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
        (@native_oplax_shape_reindex S P j)));
