/*
  Native nerve construction and laws.
  Audited source: native_cube_reverse_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_append_composition;

symbol RawReverseCompositionPath [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode p n)
    (@raw_cube_reverse p n (@raw_cube_comp p q n g f))
    (@raw_cube_comp p q n (@raw_cube_reverse q n g) (@raw_cube_reverse p q f));

symbol RawReverseCompositionLaw [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawReverseCompositionPath p q n g f));

symbol raw_cube_reverse_composition [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawReverseCompositionLaw q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawReverseCompositionLaw q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawReverseCompositionPath p zero zero raw_cube_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawReverseCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_trans _ _ _ _
          (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode p (succ n))
            (λ h, @raw_cube_append_left p n h) _ _ (ih p f))
          (@eq_sym _ _ _ (@raw_cube_append_composition_outer_left q n
            (@raw_cube_reverse q n g) p (@raw_cube_reverse p q f))))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawReverseCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_trans _ _ _ _
          (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode p (succ n))
            (λ h, @raw_cube_append_right p n h) _ _ (ih p f))
          (@eq_sym _ _ _ (@raw_cube_append_composition_outer_right q n
            (@raw_cube_reverse q n g) p (@raw_cube_reverse p q f))))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawReverseCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawReverseCompositionPath p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode p (succ n))
                (λ h, @raw_cube_append_left p n h) _ _ (ih p f))
              (@eq_sym _ _ _ (@raw_cube_append_composition_keep_left q n
                (@raw_cube_reverse q n g) p (@raw_cube_reverse p q f))))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode p (succ n))
                (λ h, @raw_cube_append_right p n h) _ _ (ih p f))
              (@eq_sym _ _ _ (@raw_cube_append_composition_keep_right q n
                (@raw_cube_reverse q n g) p (@raw_cube_reverse p q f))))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode (succ p) (succ n))
                (λ h, @raw_cube_append_keep p n h) _ _ (ih p f))
              (@eq_sym _ _ _ (@raw_cube_append_composition_keep_keep q n
                (@raw_cube_reverse q n g) p (@raw_cube_reverse p q f))))) q n g;
