/*
  Native nerve construction and laws.
  Audited source: native_simplex_reverse_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_append_composition;

symbol SimplexRawReverseCompositionPath [p q n : τ Nat_grpd]
 (g : τ (RawFaceCode q n)) (f : τ (RawFaceCode p q)) : Grpd
≔ @= (RawFaceCode p n)
    (@raw_simplex_reverse p n (@raw_face_comp p q n g f))
    (@raw_face_comp p q n (@raw_simplex_reverse q n g) (@raw_simplex_reverse p q f));

symbol SimplexRawReverseCompositionLaw [q n : τ Nat_grpd] (g : τ (RawFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawFaceCode p q) (λ f, @SimplexRawReverseCompositionPath p q n g f));

symbol raw_simplex_reverse_composition [q n : τ Nat_grpd] (g : τ (RawFaceCode q n))
 : τ (@SimplexRawReverseCompositionLaw q n g)
≔ @ind_RawFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n), @SimplexRawReverseCompositionLaw q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero),
      @raw_simplex_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero), @SimplexRawReverseCompositionPath p zero zero raw_face_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawReverseCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
        @eq_trans _ _ _ _
          (@eq_ap (RawFaceCode p n) (RawFaceCode p (succ n))
            (λ h, @raw_simplex_append_skip p n h) _ _ (ih p f))
          (@eq_sym _ _ _ (@raw_simplex_append_composition_outer_skip q n
            (@raw_simplex_reverse q n g) p (@raw_simplex_reverse p q f))))

    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawReverseCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
        @raw_simplex_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
            @SimplexRawReverseCompositionPath p (succ q) (succ n) (@raw_face_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (RawFaceCode p n) (RawFaceCode p (succ n))
                (λ h, @raw_simplex_append_skip p n h) _ _ (ih p f))
              (@eq_sym _ _ _ (@raw_simplex_append_composition_keep_skip q n
                (@raw_simplex_reverse q n g) p (@raw_simplex_reverse p q f))))

          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (RawFaceCode p n) (RawFaceCode (succ p) (succ n))
                (λ h, @raw_simplex_append_keep p n h) _ _ (ih p f))
              (@eq_sym _ _ _ (@raw_simplex_append_composition_keep_keep q n
                (@raw_simplex_reverse q n g) p (@raw_simplex_reverse p q f))))) q n g;
