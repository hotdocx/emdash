/*
  Native nerve construction and laws.
  Audited source: native_join_recursive_encoder.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_recursive_admission;

// Positive shapes begin at the walking arrow and prepend a terminal join.
symbol native_positive_join_shape (n : τ Nat_grpd) : Cat
≔ @nat_elim (λ _ : τ Nat_grpd, Obj Cat_cat) WalkingArrow_cat
    (λ _ : τ Nat_grpd, λ S : Cat, native_join_cone_cat S) n;

// Each step first acts on the previous whole coefficient map, then applies
// the actual admitted join realizer. No inverse or equality is an input.
symbol native_positive_join_encoder (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_positive_coeff n)
     (native_oplax_diagram_coeff (native_positive_join_shape n)))
≔ @nat_elim
    (λ k : τ Nat_grpd, @StrictTransfor Cat_cart Cat_cart (native_simplex_positive_coeff k)
      (native_oplax_diagram_coeff (native_positive_join_shape k)))
    native_join_walking_encoder_cart
    (λ k : τ Nat_grpd,
     λ U : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_positive_coeff k)
       (native_oplax_diagram_coeff (native_positive_join_shape k))),
     @comp_fapp0 (Functor_cart_cat Cat_cart Cat_cart)
       (native_simplex_step_coeff (native_simplex_positive_coeff k))
       (native_simplex_step_coeff (native_oplax_diagram_coeff (native_positive_join_shape k)))
       (native_oplax_diagram_coeff (native_join_cone_cat (native_positive_join_shape k)))
       (native_join_realizer_cart (native_positive_join_shape k))
       (@native_simplex_step_transfor (native_simplex_positive_coeff k)
         (native_oplax_diagram_coeff (native_positive_join_shape k)) U)) n;

symbol native_positive_join_encode (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (native_simplex_cat C (succ n))
     (Functor_oplax_cat (native_positive_join_shape n) C))
≔ @tapp0_fapp0 Cat_cart Cat_cart (native_simplex_positive_coeff n)
    (native_oplax_diagram_coeff (native_positive_join_shape n)) C
    (@strict_transfor Cat_cart Cat_cart (native_simplex_positive_coeff n)
      (native_oplax_diagram_coeff (native_positive_join_shape n)) (native_positive_join_encoder n));

// Extend the map to dimension zero by the existing actual constant diagram.
symbol native_join_simplex_shape (n : τ Nat_grpd) : Cat
≔ @nat_elim (λ _ : τ Nat_grpd, Obj Cat_cat) Terminal_cat
    (λ k : τ Nat_grpd, λ _ : Cat, native_positive_join_shape k) n;

symbol native_join_simplex_encode (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (native_simplex_cat C n) (Functor_oplax_cat (native_join_simplex_shape n) C))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (native_simplex_cat C k) (Functor_oplax_cat (native_join_simplex_shape k) C))
    (native_constant_diagram_exchange Terminal_cat C)
    (λ k : τ Nat_grpd,
     λ _ : τ (Functor (native_simplex_cat C k) (Functor_oplax_cat (native_join_simplex_shape k) C)),
      native_positive_join_encode C k) n;
