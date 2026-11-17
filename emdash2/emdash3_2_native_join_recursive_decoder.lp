/*
  Native nerve construction and laws.
  Audited source: native_join_recursive_decoder.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_reverse_recursive_admission;

symbol native_positive_join_decoder (n : τ Nat_grpd)
 : τ (@StrictTransfor Cat_cart Cat_cart
     (native_oplax_diagram_coeff (native_positive_join_shape n))
     (native_simplex_positive_coeff n))
≔ @nat_elim
    (λ k : τ Nat_grpd, @StrictTransfor Cat_cart Cat_cart
      (native_oplax_diagram_coeff (native_positive_join_shape k))
      (native_simplex_positive_coeff k))
    native_join_walking_observer_cart
    (λ k : τ Nat_grpd,
     λ U : τ (@StrictTransfor Cat_cart Cat_cart
       (native_oplax_diagram_coeff (native_positive_join_shape k))
       (native_simplex_positive_coeff k)),
     @comp_fapp0 (Functor_cart_cat Cat_cart Cat_cart)
       (native_oplax_diagram_coeff (native_join_cone_cat (native_positive_join_shape k)))
       (native_simplex_step_coeff (native_oplax_diagram_coeff (native_positive_join_shape k)))
       (native_simplex_step_coeff (native_simplex_positive_coeff k))
       (@native_simplex_step_transfor (native_oplax_diagram_coeff (native_positive_join_shape k))
         (native_simplex_positive_coeff k) U)
       (native_join_reverse_cart (native_positive_join_shape k))) n;

symbol native_positive_join_decode (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (Functor_oplax_cat (native_positive_join_shape n) C)
     (native_simplex_cat C (succ n)))
≔ @tapp0_fapp0 Cat_cart Cat_cart
    (native_oplax_diagram_coeff (native_positive_join_shape n)) (native_simplex_positive_coeff n) C
    (@strict_transfor Cat_cart Cat_cart
      (native_oplax_diagram_coeff (native_positive_join_shape n)) (native_simplex_positive_coeff n)
      (native_positive_join_decoder n));

// Degree zero observes the unique vertex, using the existing whole evaluator.
symbol native_join_simplex_decode (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (Functor_oplax_cat (native_join_simplex_shape n) C) (native_simplex_cat C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (Functor_oplax_cat (native_join_simplex_shape k) C) (native_simplex_cat C k))
    (@diagram_oplax_evaluation_at_func Terminal_cat C Terminal_obj)
    (λ k : τ Nat_grpd,
     λ _ : τ (Functor (Functor_oplax_cat (native_join_simplex_shape k) C) (native_simplex_cat C k)),
     native_positive_join_decode C k) n;
