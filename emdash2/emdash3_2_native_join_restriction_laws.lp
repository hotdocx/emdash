/*
  Native nerve construction and laws.
  Audited source: native_join_restriction_laws.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_shape_reindex;
require open emdash.emdash3_2_strict_functor_actions;

symbol native_oplax_shape_identity_path (S : Cat)
 : τ (@= (@StrictTransfor Cat_cart Cat_cart (native_oplax_diagram_coeff S) (native_oplax_diagram_coeff S))
    (@native_oplax_shape_reindex S S (@id_func S))
    (@id (Functor_cart_cat Cat_cart Cat_cart) (native_oplax_diagram_coeff S)))
≔ @eq_refl _ _;

// Preserve a known arrow-composition path through an arbitrary strict functor.
// Prove this with neutral heads, then specialize to the actual whiskering
// and duality owners. All equation arguments remain in proof producers.
symbol native_join_functor_composition_after_path [A B : Cat]
 (F : τ (Functor A B)) [x y z : τ (Obj A)]
 (u : τ (Hom A x y)) (v : τ (Hom A y z)) (w : τ (Hom A x z))
 (p : τ (@= (Hom A x z) w (@comp_fapp0 A x y z v u)))
 : τ (@= (Hom B (fapp0 F x) (fapp0 F z))
    (@fapp1_fapp0 A B F x z w)
    (@comp_fapp0 B (fapp0 F x) (fapp0 F y) (fapp0 F z)
      (@fapp1_fapp0 A B F y z v) (@fapp1_fapp0 A B F x y u)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Hom A x z) (Hom B (fapp0 F x) (fapp0 F z))
      (λ h : τ (Hom A x z), @fapp1_fapp0 A B F x z h) _ _ p)
    (@functor_composition_path A B F x y z v u);

symbol native_oplax_shape_hom_composition_path [S P Q : Cat]
 (j : τ (Functor S P)) (k : τ (Functor P Q))
 : τ (@= (Hom (Functor_cart_cat Cat_cart Cat_cart)
      (native_lax_diagram_coeff (OddDual_cat Q)) (native_lax_diagram_coeff (OddDual_cat S)))
    (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat Q) (OddDual_cat S)
      (@OddDual_func S Q (@comp_cat_fapp0 S P Q k j)))
    (@comp_fapp0 (Functor_cart_cat Cat_cart Cat_cart)
      (native_lax_diagram_coeff (OddDual_cat Q)) (native_lax_diagram_coeff (OddDual_cat P))
      (native_lax_diagram_coeff (OddDual_cat S))
      (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat P) (OddDual_cat S) (@OddDual_func S P j))
      (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat Q) (OddDual_cat P) (@OddDual_func P Q k))))
≔ @eq_refl _ _;

symbol native_oplax_shape_raw_composition_path [S P Q : Cat]
 (j : τ (Functor S P)) (k : τ (Functor P Q))
 : τ (@= (Hom (Functor_cart_cat (EvenDual_cat Cat_cart) Cat_cart)
      (native_oplax_shape_raw Q) (native_oplax_shape_raw S))
    (@native_oplax_shape_raw_map S Q (@comp_cat_fapp0 S P Q k j))
    (@comp_fapp0 (Functor_cart_cat (EvenDual_cat Cat_cart) Cat_cart)
      (native_oplax_shape_raw Q) (native_oplax_shape_raw P) (native_oplax_shape_raw S)
      (@native_oplax_shape_raw_map S P j) (@native_oplax_shape_raw_map P Q k)))
≔ @native_join_functor_composition_after_path
    (Functor_cart_cat Cat_cart Cat_cart) (Functor_cart_cat (EvenDual_cat Cat_cart) Cat_cart)
    (@comp_cat_con_cart_func (EvenDual_cat Cat_cart) Cat_cart Cat_cart native_odd_cart_coeff)
    (native_lax_diagram_coeff (OddDual_cat Q)) (native_lax_diagram_coeff (OddDual_cat P))
    (native_lax_diagram_coeff (OddDual_cat S))
    (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat Q) (OddDual_cat P) (@OddDual_func P Q k))
    (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat P) (OddDual_cat S) (@OddDual_func S P j))
    (@hom_int_precomp_func Cat_cat Cat_cart Cat_cart_include (OddDual_cat Q) (OddDual_cat S)
      (@OddDual_func S Q (@comp_cat_fapp0 S P Q k j)))
    (@native_oplax_shape_hom_composition_path S P Q j k);

symbol native_oplax_shape_even_composition_path [S P Q : Cat]
 (j : τ (Functor S P)) (k : τ (Functor P Q))
 : τ (@= (Hom (Functor_cart_cat Cat_cart (EvenDual_cat Cat_cart))
      (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q))
      (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw S)))
    (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q) (native_oplax_shape_raw S)
      (@native_oplax_shape_raw_map S Q (@comp_cat_fapp0 S P Q k j)))
    (@comp_fapp0 (Functor_cart_cat Cat_cart (EvenDual_cat Cat_cart))
      (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q))
      (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw P))
      (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw S))
      (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw P) (native_oplax_shape_raw S)
        (@native_oplax_shape_raw_map S P j))
      (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q) (native_oplax_shape_raw P)
        (@native_oplax_shape_raw_map P Q k))))
≔ @native_join_functor_composition_after_path
    (EvenDual_cat (Functor_cart_cat (EvenDual_cat Cat_cart) Cat_cart))
    (Functor_cart_cat Cat_cart (EvenDual_cat Cat_cart))
    (EvenDual_cart_func_func (EvenDual_cat Cat_cart) Cat_cart)
    (native_oplax_shape_raw Q) (native_oplax_shape_raw P) (native_oplax_shape_raw S)
    (@native_oplax_shape_raw_map P Q k) (@native_oplax_shape_raw_map S P j)
    (@native_oplax_shape_raw_map S Q (@comp_cat_fapp0 S P Q k j))
    (@native_oplax_shape_raw_composition_path S P Q j k);

symbol native_oplax_shape_composition_path [S P Q : Cat]
 (j : τ (Functor S P)) (k : τ (Functor P Q))
 : τ (@= (@StrictTransfor Cat_cart Cat_cart (native_oplax_diagram_coeff Q) (native_oplax_diagram_coeff S))
    (@native_oplax_shape_reindex S Q (@comp_cat_fapp0 S P Q k j))
    (@comp_fapp0 (Functor_cart_cat Cat_cart Cat_cart)
      (native_oplax_diagram_coeff Q) (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
      (@native_oplax_shape_reindex S P j) (@native_oplax_shape_reindex P Q k)))
≔ @native_join_functor_composition_after_path
    (Functor_cart_cat Cat_cart (EvenDual_cat Cat_cart)) (Functor_cart_cat Cat_cart Cat_cart)
    (@comp_cat_cov_cart_func Cat_cart (EvenDual_cat Cat_cart) Cat_cart native_odd_cart_coeff)
    (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q))
    (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw P))
    (@EvenDual_func (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw S))
    (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q) (native_oplax_shape_raw P)
      (@native_oplax_shape_raw_map P Q k))
    (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw P) (native_oplax_shape_raw S)
      (@native_oplax_shape_raw_map S P j))
    (@EvenDual_transf (EvenDual_cat Cat_cart) Cat_cart (native_oplax_shape_raw Q) (native_oplax_shape_raw S)
      (@native_oplax_shape_raw_map S Q (@comp_cat_fapp0 S P Q k j)))
    (@native_oplax_shape_even_composition_path S P Q j k);
