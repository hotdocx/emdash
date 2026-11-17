/*
  Native nerve construction and laws.
  Audited source: native_simplex_all_inverse.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_zero_comparison;

symbol NativeSimplexAllBeta (C : Cat) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (native_simplex_cat C n) (native_simplex_cat C n))
    (@comp_cat_fapp0 _ _ _ (native_join_simplex_decode C n) (native_join_simplex_encode C n))
    (@id_func (native_simplex_cat C n));

symbol NativeSimplexAllEta (C : Cat) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (Functor_oplax_cat (native_join_simplex_shape n) C)
      (Functor_oplax_cat (native_join_simplex_shape n) C))
    (@comp_cat_fapp0 _ _ _ (native_join_simplex_encode C n) (native_join_simplex_decode C n))
    (@id_func (Functor_oplax_cat (native_join_simplex_shape n) C));

symbol NativeSimplexAllLaws (C : Cat) (n : τ Nat_grpd) : Grpd
≔ Product_grpd (NativeSimplexAllBeta C n) (NativeSimplexAllEta C n);

symbol native_simplex_all_laws (C : Cat) (n : τ Nat_grpd)
 : τ (NativeSimplexAllLaws C n)
≔ @nat_elim (λ k : τ Nat_grpd, NativeSimplexAllLaws C k)
    (@Struct_sigma (NativeSimplexAllBeta C zero)
      (λ _ : τ (NativeSimplexAllBeta C zero), NativeSimplexAllEta C zero)
      (native_simplex_zero_decode_encode C) (native_simplex_zero_encode_decode C))
    (λ k : τ Nat_grpd, λ _ : τ (NativeSimplexAllLaws C k),
      @Struct_sigma (NativeSimplexAllBeta C (succ k))
        (λ _ : τ (NativeSimplexAllBeta C (succ k)), NativeSimplexAllEta C (succ k))
        (@iso_evidence_left Cat_cat _ _ (native_positive_simplex_iso C k))
        (@iso_evidence_right Cat_cat _ _ (native_positive_simplex_iso C k))) n;

symbol native_simplex_iso (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (native_simplex_cat C n)
       (Functor_oplax_cat (native_join_simplex_shape n) C))
≔ @iso_evidence_intro Cat_cat _ _ (native_join_simplex_encode C n) (native_join_simplex_decode C n)
    (sigma_Fst (native_simplex_all_laws C n)) (sigma_Snd (native_simplex_all_laws C n));

symbol native_simplex_omega_along (C : Cat) (n : τ Nat_grpd)
 : τ (@OmegaEquivAlong Cat_cat (native_simplex_cat C n)
       (Functor_oplax_cat (native_join_simplex_shape n) C) (native_join_simplex_encode C n))
≔ @iso_evidence_omega_along Cat_cat _ _ (native_simplex_iso C n);
