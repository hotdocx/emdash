/*
  Native nerve construction and laws.
  Audited source: native_cube_append_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_word_cases;
require open emdash.emdash3_2_native_cube_word_reversal;

symbol RawAppendComposition_outer_left [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode p (succ n)) (@raw_cube_comp p q (succ n) (@raw_cube_append_left q n g) f) (@raw_cube_append_left p n (@raw_cube_comp p q n g f));

symbol RawAppendCompositionLaw_outer_left [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawAppendComposition_outer_left p q n g f));

symbol raw_cube_append_composition_outer_left [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawAppendCompositionLaw_outer_left q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawAppendCompositionLaw_outer_left q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawAppendComposition_outer_left p zero zero raw_cube_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_outer_left q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_outer_left q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_outer_left q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawAppendComposition_outer_left p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_cube_keep p (succ n) h) _ _ (ih p f))) q n g;

symbol RawAppendComposition_outer_right [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode p (succ n)) (@raw_cube_comp p q (succ n) (@raw_cube_append_right q n g) f) (@raw_cube_append_right p n (@raw_cube_comp p q n g f));

symbol RawAppendCompositionLaw_outer_right [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawAppendComposition_outer_right p q n g f));

symbol raw_cube_append_composition_outer_right [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawAppendCompositionLaw_outer_right q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawAppendCompositionLaw_outer_right q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawAppendComposition_outer_right p zero zero raw_cube_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_outer_right q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_outer_right q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_outer_right q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawAppendComposition_outer_right p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_cube_keep p (succ n) h) _ _ (ih p f))) q n g;

symbol RawAppendComposition_keep_left [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode p (succ n)) (@raw_cube_comp p (succ q) (succ n) (@raw_cube_append_keep q n g) (@raw_cube_append_left p q f)) (@raw_cube_append_left p n (@raw_cube_comp p q n g f));

symbol RawAppendCompositionLaw_keep_left [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawAppendComposition_keep_left p q n g f));

symbol raw_cube_append_composition_keep_left [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawAppendCompositionLaw_keep_left q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawAppendCompositionLaw_keep_left q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawAppendComposition_keep_left p zero zero raw_cube_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_left q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_left q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_left q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawAppendComposition_keep_left p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_cube_keep p (succ n) h) _ _ (ih p f))) q n g;

symbol RawAppendComposition_keep_right [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode p (succ n)) (@raw_cube_comp p (succ q) (succ n) (@raw_cube_append_keep q n g) (@raw_cube_append_right p q f)) (@raw_cube_append_right p n (@raw_cube_comp p q n g f));

symbol RawAppendCompositionLaw_keep_right [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawAppendComposition_keep_right p q n g f));

symbol raw_cube_append_composition_keep_right [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawAppendCompositionLaw_keep_right q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawAppendCompositionLaw_keep_right q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawAppendComposition_keep_right p zero zero raw_cube_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_right q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_right q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_right q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawAppendComposition_keep_right p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_left p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
              (λ h, @raw_cube_right p (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_cube_keep p (succ n) h) _ _ (ih p f))) q n g;

symbol RawAppendComposition_keep_keep [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode (succ p) (succ n)) (@raw_cube_comp (succ p) (succ q) (succ n) (@raw_cube_append_keep q n g) (@raw_cube_append_keep p q f)) (@raw_cube_append_keep p n (@raw_cube_comp p q n g f));

symbol RawAppendCompositionLaw_keep_keep [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawAppendComposition_keep_keep p q n g f));

symbol raw_cube_append_composition_keep_keep [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawAppendCompositionLaw_keep_keep q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawAppendCompositionLaw_keep_keep q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawAppendComposition_keep_keep p zero zero raw_cube_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_keep q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
          (λ h, @raw_cube_left (succ p) (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_keep q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
          (λ h, @raw_cube_right (succ p) (succ n) h) _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawAppendCompositionLaw_keep_keep q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawAppendComposition_keep_keep p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_cube_left (succ p) (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_cube_right (succ p) (succ n) h) _ _ (ih p f))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ (succ p)) (succ (succ n)))
              (λ h, @raw_cube_keep (succ p) (succ n) h) _ _ (ih p f))) q n g;
