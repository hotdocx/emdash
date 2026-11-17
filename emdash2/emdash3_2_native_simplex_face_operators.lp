/*
  Native nerve construction and laws.
  Audited source: native_simplex_face_operators.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_recursive_encoder;
require open emdash.emdash3_2_face_realization;

symbol native_join_tail_inclusion (n : τ Nat_grpd)
 : τ (Functor (native_join_simplex_shape n) (native_join_simplex_shape (succ n)))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (native_join_simplex_shape k) (native_join_simplex_shape (succ k)))
    (@join_snd_func Terminal_cat Terminal_cat)
    (λ k : τ Nat_grpd, λ _ : τ (Functor (native_join_simplex_shape k) (native_join_simplex_shape (succ k))),
      @join_snd_func Terminal_cat (native_positive_join_shape k)) n;

symbol native_join_apex_inclusion (n : τ Nat_grpd)
 : τ (Functor Terminal_cat (native_join_simplex_shape (succ n)))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor Terminal_cat (native_join_simplex_shape (succ k)))
    (@join_fst_func Terminal_cat Terminal_cat)
    (λ k : τ Nat_grpd, λ _ : τ (Functor Terminal_cat (native_join_simplex_shape (succ k))),
      @join_fst_func Terminal_cat (native_positive_join_shape k)) n;

symbol NativeJoinSuccessorMapType (p n : τ Nat_grpd) : Grpd
≔ Function_grpd
    (Functor (native_join_simplex_shape p) (native_join_simplex_shape n))
    (Functor (native_join_simplex_shape (succ p)) (native_join_simplex_shape (succ n)));

// Nat cases only expose the existing WalkingArrow/positive-shape aliases.
// All four cases are the same generic join_map(id_1,F).
symbol native_join_successor_map (p n : τ Nat_grpd) : τ (NativeJoinSuccessorMapType p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeJoinSuccessorMapType p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, NativeJoinSuccessorMapType zero n)
        (λ F : τ (Functor Terminal_cat Terminal_cat),
          @join_map_func Terminal_cat Terminal_cat Terminal_cat Terminal_cat (@id_func Terminal_cat) F)
        (λ k : τ Nat_grpd, λ _ : τ (NativeJoinSuccessorMapType zero k),
          λ F : τ (Functor Terminal_cat (native_join_simplex_shape (succ k))),
            @join_map_func Terminal_cat Terminal_cat Terminal_cat (native_positive_join_shape k)
              (@id_func Terminal_cat) F) n)
    (λ k : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeJoinSuccessorMapType k n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, NativeJoinSuccessorMapType (succ k) n)
          (λ F : τ (Functor (native_join_simplex_shape (succ k)) Terminal_cat),
            @join_map_func Terminal_cat (native_positive_join_shape k) Terminal_cat Terminal_cat
              (@id_func Terminal_cat) F)
          (λ m : τ Nat_grpd, λ _ : τ (NativeJoinSuccessorMapType (succ k) m),
            λ F : τ (Functor (native_join_simplex_shape (succ k)) (native_join_simplex_shape (succ m))),
              @join_map_func Terminal_cat (native_positive_join_shape k) Terminal_cat (native_positive_join_shape m)
                (@id_func Terminal_cat) F) n) p n;
