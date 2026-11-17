/*
  Native nerve construction and laws.
  Audited source: native_simplex_append_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_word_cases;
require open emdash.emdash3_2_native_simplex_face_reversal;

symbol SimplexRawAppendComposition_outer_skip [p q n : τ Nat_grpd]
 (g : τ (RawFaceCode q n)) (f : τ (RawFaceCode p q)) : Grpd
≔ @= (RawFaceCode p (succ n)) (@raw_face_comp p q (succ n) (@raw_simplex_append_skip q n g) f) (@raw_simplex_append_skip p n (@raw_face_comp p q n g f));

symbol SimplexRawAppendCompositionLaw_outer_skip [q n : τ Nat_grpd] (g : τ (RawFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawFaceCode p q) (λ f, @SimplexRawAppendComposition_outer_skip p q n g f));

symbol raw_simplex_append_composition_outer_skip [q n : τ Nat_grpd] (g : τ (RawFaceCode q n))
 : τ (@SimplexRawAppendCompositionLaw_outer_skip q n g)
≔ @ind_RawFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n), @SimplexRawAppendCompositionLaw_outer_skip q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero),
      @raw_simplex_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero), @SimplexRawAppendComposition_outer_skip p zero zero raw_face_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawAppendCompositionLaw_outer_skip q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
        @eq_ap (RawFaceCode p (succ n)) (RawFaceCode p (succ (succ n)))
          (λ h, @raw_face_skip p (succ n) h) _ _ (ih p f))

    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawAppendCompositionLaw_outer_skip q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
        @raw_simplex_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
            @SimplexRawAppendComposition_outer_skip p (succ q) (succ n) (@raw_face_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_ap (RawFaceCode p (succ n)) (RawFaceCode p (succ (succ n)))
              (λ h, @raw_face_skip p (succ n) h) _ _ (ih p f))

          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_ap (RawFaceCode p (succ n)) (RawFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_face_keep p (succ n) h) _ _ (ih p f))) q n g;

symbol SimplexRawAppendComposition_keep_skip [p q n : τ Nat_grpd]
 (g : τ (RawFaceCode q n)) (f : τ (RawFaceCode p q)) : Grpd
≔ @= (RawFaceCode p (succ n)) (@raw_face_comp p (succ q) (succ n) (@raw_simplex_append_keep q n g) (@raw_simplex_append_skip p q f)) (@raw_simplex_append_skip p n (@raw_face_comp p q n g f));

symbol SimplexRawAppendCompositionLaw_keep_skip [q n : τ Nat_grpd] (g : τ (RawFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawFaceCode p q) (λ f, @SimplexRawAppendComposition_keep_skip p q n g f));

symbol raw_simplex_append_composition_keep_skip [q n : τ Nat_grpd] (g : τ (RawFaceCode q n))
 : τ (@SimplexRawAppendCompositionLaw_keep_skip q n g)
≔ @ind_RawFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n), @SimplexRawAppendCompositionLaw_keep_skip q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero),
      @raw_simplex_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero), @SimplexRawAppendComposition_keep_skip p zero zero raw_face_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawAppendCompositionLaw_keep_skip q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
        @eq_ap (RawFaceCode p (succ n)) (RawFaceCode p (succ (succ n)))
          (λ h, @raw_face_skip p (succ n) h) _ _ (ih p f))

    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawAppendCompositionLaw_keep_skip q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
        @raw_simplex_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
            @SimplexRawAppendComposition_keep_skip p (succ q) (succ n) (@raw_face_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_ap (RawFaceCode p (succ n)) (RawFaceCode p (succ (succ n)))
              (λ h, @raw_face_skip p (succ n) h) _ _ (ih p f))

          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_ap (RawFaceCode p (succ n)) (RawFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_face_keep p (succ n) h) _ _ (ih p f))) q n g;

symbol SimplexRawAppendComposition_keep_keep [p q n : τ Nat_grpd]
 (g : τ (RawFaceCode q n)) (f : τ (RawFaceCode p q)) : Grpd
≔ @= (RawFaceCode (succ p) (succ n)) (@raw_face_comp (succ p) (succ q) (succ n) (@raw_simplex_append_keep q n g) (@raw_simplex_append_keep p q f)) (@raw_simplex_append_keep p n (@raw_face_comp p q n g f));

symbol SimplexRawAppendCompositionLaw_keep_keep [q n : τ Nat_grpd] (g : τ (RawFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawFaceCode p q) (λ f, @SimplexRawAppendComposition_keep_keep p q n g f));

symbol raw_simplex_append_composition_keep_keep [q n : τ Nat_grpd] (g : τ (RawFaceCode q n))
 : τ (@SimplexRawAppendCompositionLaw_keep_keep q n g)
≔ @ind_RawFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n), @SimplexRawAppendCompositionLaw_keep_keep q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero),
      @raw_simplex_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p zero), @SimplexRawAppendComposition_keep_keep p zero zero raw_face_nil f)
        (@eq_refl _ _))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawAppendCompositionLaw_keep_keep q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
        @eq_ap (RawFaceCode (succ p) (succ n)) (RawFaceCode (succ p) (succ (succ n)))
          (λ h, @raw_face_skip (succ p) (succ n) h) _ _ (ih p f))

    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode q n),
      λ ih : τ (@SimplexRawAppendCompositionLaw_keep_keep q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
        @raw_simplex_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p (succ q)),
            @SimplexRawAppendComposition_keep_keep p (succ q) (succ n) (@raw_face_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_ap (RawFaceCode (succ p) (succ n)) (RawFaceCode (succ p) (succ (succ n)))
              (λ h, @raw_face_skip (succ p) (succ n) h) _ _ (ih p f))

          (λ p : τ Nat_grpd, λ f : τ (RawFaceCode p q),
            @eq_ap (RawFaceCode (succ p) (succ n)) (RawFaceCode (succ (succ p)) (succ (succ n)))
              (λ h, @raw_face_keep (succ p) (succ n) h) _ _ (ih p f))) q n g;
