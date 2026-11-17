/*
  Native nerve construction and laws.
  Audited source: native_simplex_word_cases.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_identity_words;

symbol SimplexZeroMotive : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, Function_grpd (RawFaceCode p zero) Grpd_grpd);

symbol SimplexZeroCaseType (p n : τ Nat_grpd) (f : τ (RawFaceCode p n)) : Grpd
≔ @nat_elim (λ n : τ Nat_grpd, Function_grpd (RawFaceCode p n) Grpd_grpd)
    (λ f : τ (RawFaceCode p zero), @Pi_grpd SimplexZeroMotive (λ P,
      Function_grpd (P zero raw_face_nil) (P p f)))
    (λ n : τ Nat_grpd, λ _ : τ (Function_grpd (RawFaceCode p n) Grpd_grpd),
      λ _ : τ (RawFaceCode p (succ n)), Unit_grpd) n f;

symbol raw_simplex_zero_case [p n : τ Nat_grpd] (f : τ (RawFaceCode p n))
 : τ (SimplexZeroCaseType p n f)
≔ @ind_RawFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n), SimplexZeroCaseType p n f)
    (λ P : τ SimplexZeroMotive, λ z : τ (P zero raw_face_nil), z)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n), λ _ : τ (SimplexZeroCaseType p n f), tt)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n), λ _ : τ (SimplexZeroCaseType p n f), tt) p n f;

symbol raw_simplex_zero_elim [p : τ Nat_grpd] (f : τ (RawFaceCode p zero))
 (P : τ SimplexZeroMotive) (z : τ (P zero raw_face_nil)) : τ (P p f)
≔ @raw_simplex_zero_case p zero f P z;

symbol raw_simplex_nonempty_zero_elim [p : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) zero)) (A : Grpd) : τ A
≔ @raw_simplex_zero_elim (succ p) f
    (λ q : τ Nat_grpd, λ _ : τ (RawFaceCode q zero),
      @nat_elim (λ _ : τ Nat_grpd, Grpd_grpd) Unit_grpd
        (λ _ : τ Nat_grpd, λ _ : Grpd, A) q) tt;

symbol SimplexHeadMotive (n : τ Nat_grpd) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, Function_grpd (RawFaceCode p (succ n)) Grpd_grpd);

symbol SimplexHeadSkipCase (n : τ Nat_grpd) (P : τ (SimplexHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd (RawFaceCode p n) (λ f, P p (@raw_face_skip p n f)));

symbol SimplexHeadKeepCase (n : τ Nat_grpd) (P : τ (SimplexHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd (RawFaceCode p n) (λ f, P (succ p) (@raw_face_keep p n f)));

symbol SimplexHeadCaseType (p n : τ Nat_grpd) (f : τ (RawFaceCode p n)) : Grpd
≔ @nat_elim (λ n : τ Nat_grpd, Function_grpd (RawFaceCode p n) Grpd_grpd)
    (λ _ : τ (RawFaceCode p zero), Unit_grpd)
    (λ n : τ Nat_grpd, λ _ : τ (Function_grpd (RawFaceCode p n) Grpd_grpd),
      λ f : τ (RawFaceCode p (succ n)),
        @Pi_grpd (SimplexHeadMotive n) (λ P,
          Function_grpd (SimplexHeadSkipCase n P) (Function_grpd (SimplexHeadKeepCase n P) (P p f)))) n f;

symbol raw_simplex_head_case [p n : τ Nat_grpd] (f : τ (RawFaceCode p n))
 : τ (SimplexHeadCaseType p n f)
≔ @ind_RawFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n), SimplexHeadCaseType p n f)
    tt
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n), λ _ : τ (SimplexHeadCaseType p n f),
      λ P : τ (SimplexHeadMotive n), λ s : τ (SimplexHeadSkipCase n P), λ k : τ (SimplexHeadKeepCase n P), s p f)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n), λ _ : τ (SimplexHeadCaseType p n f),
      λ P : τ (SimplexHeadMotive n), λ s : τ (SimplexHeadSkipCase n P), λ k : τ (SimplexHeadKeepCase n P), k p f) p n f;

symbol raw_simplex_head_elim [p n : τ Nat_grpd] (f : τ (RawFaceCode p (succ n)))
 (P : τ (SimplexHeadMotive n)) (s : τ (SimplexHeadSkipCase n P)) (k : τ (SimplexHeadKeepCase n P)) : τ (P p f)
≔ @raw_simplex_head_case p (succ n) f P s k;

symbol SimplexPositiveHeadMotive (n : τ Nat_grpd) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, Function_grpd (RawFaceCode (succ p) (succ n)) Grpd_grpd);

symbol simplex_positive_head_lift (n : τ Nat_grpd) (P : τ (SimplexPositiveHeadMotive n))
 (p : τ Nat_grpd) : τ (Function_grpd (RawFaceCode p (succ n)) Grpd_grpd)
≔ @nat_elim (λ p : τ Nat_grpd, Function_grpd (RawFaceCode p (succ n)) Grpd_grpd)
    (λ _ : τ (RawFaceCode zero (succ n)), Unit_grpd)
    (λ p : τ Nat_grpd, λ _ : τ (Function_grpd (RawFaceCode p (succ n)) Grpd_grpd),
      λ f : τ (RawFaceCode (succ p) (succ n)), P p f) p;

symbol SimplexPositiveHeadSkipCase (n : τ Nat_grpd) (P : τ (SimplexPositiveHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd (RawFaceCode (succ p) n)
    (λ f, P p (@raw_face_skip (succ p) n f)));

symbol SimplexPositiveHeadKeepCase (n : τ Nat_grpd) (P : τ (SimplexPositiveHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd (RawFaceCode p n)
    (λ f, P p (@raw_face_keep p n f)));

symbol raw_simplex_positive_head_elim [p n : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ n)))
 (P : τ (SimplexPositiveHeadMotive n))
 (s : τ (SimplexPositiveHeadSkipCase n P)) (k : τ (SimplexPositiveHeadKeepCase n P)) : τ (P p f)
≔ @raw_simplex_head_elim (succ p) n f (simplex_positive_head_lift n P)
    (@nat_elim
      (λ q : τ Nat_grpd, @Pi_grpd (RawFaceCode q n)
        (λ g, simplex_positive_head_lift n P q (@raw_face_skip q n g)))
      (λ _ : τ (RawFaceCode zero n), tt)
      (λ q : τ Nat_grpd,
        λ _ : τ (@Pi_grpd (RawFaceCode q n) (λ g, simplex_positive_head_lift n P q (@raw_face_skip q n g))),
        λ g : τ (RawFaceCode (succ q) n), s q g))
    (λ q : τ Nat_grpd, λ g : τ (RawFaceCode q n), k q g);

symbol raw_simplex_one_vertex_elim [p : τ Nat_grpd]
 (f : τ (RawFaceCode (succ p) (succ zero)))
 (P : τ (SimplexPositiveHeadMotive zero))
 (z : τ (P zero (@raw_face_keep zero zero raw_face_nil))) : τ (P p f)
≔ @raw_simplex_positive_head_elim p zero f P
    (λ q : τ Nat_grpd, λ g : τ (RawFaceCode (succ q) zero),
      @raw_simplex_nonempty_zero_elim q g (P q (@raw_face_skip (succ q) zero g)))
    (λ q : τ Nat_grpd, λ g : τ (RawFaceCode q zero),
      @raw_simplex_zero_elim q g
        (λ r : τ Nat_grpd, λ h : τ (RawFaceCode r zero), P r (@raw_face_keep r zero h)) z);

symbol SimplexPositiveMotive : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
    Function_grpd (RawFaceCode (succ p) (succ n)) Grpd_grpd));

symbol SimplexPositiveVertexCase (P : τ SimplexPositiveMotive) : Grpd
≔ @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, @Pi_grpd (RawFaceCode zero n)
    (λ f, P zero n (@raw_face_keep zero n f)));

symbol SimplexPositiveSkipCase (P : τ SimplexPositiveMotive) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
    @Pi_grpd (RawFaceCode (succ p) (succ n)) (λ f,
      Function_grpd (P p n f) (P p (succ n) (@raw_face_skip (succ p) (succ n) f)))));

symbol SimplexPositiveKeepCase (P : τ SimplexPositiveMotive) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd,
    @Pi_grpd (RawFaceCode (succ p) (succ n)) (λ f,
      Function_grpd (P p n f) (P (succ p) (succ n) (@raw_face_keep (succ p) (succ n) f)))));

symbol raw_simplex_positive_ind (P : τ SimplexPositiveMotive)
 (v : τ (SimplexPositiveVertexCase P)) (s : τ (SimplexPositiveSkipCase P)) (k : τ (SimplexPositiveKeepCase P))
 [p n : τ Nat_grpd] (f : τ (RawFaceCode (succ p) (succ n))) : τ (P p n f)
≔ @nat_elim
    (λ n : τ Nat_grpd, @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
      @Pi_grpd (RawFaceCode (succ p) (succ n)) (λ f, P p n f)))
    (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ zero)),
      @raw_simplex_one_vertex_elim p f (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ zero)), P p zero f)
        (v zero raw_face_nil))
    (λ n : τ Nat_grpd,
      λ ih : τ (@Pi_grpd Nat_grpd (λ p : τ Nat_grpd, @Pi_grpd (RawFaceCode (succ p) (succ n)) (λ f, P p n f))),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ (succ n))),
      @raw_simplex_positive_head_elim p (succ n) f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ (succ n))), P p (succ n) f)
        (λ p : τ Nat_grpd, λ g : τ (RawFaceCode (succ p) (succ n)), s p n g (ih p g))
        (@nat_elim
          (λ q : τ Nat_grpd, @Pi_grpd (RawFaceCode q (succ n))
            (λ g, P q (succ n) (@raw_face_keep q (succ n) g)))
          (λ g : τ (RawFaceCode zero (succ n)), v (succ n) g)
          (λ q : τ Nat_grpd,
            λ _ : τ (@Pi_grpd (RawFaceCode q (succ n)) (λ g, P q (succ n) (@raw_face_keep q (succ n) g))),
            λ g : τ (RawFaceCode (succ q) (succ n)), k q n g (ih q g)))) n p f;

// Actual code consumer used by the vertex branch of composition.
symbol raw_simplex_comp_identity_right [p n : τ Nat_grpd] (f : τ (RawFaceCode p n))
 : τ (@= (RawFaceCode p n) (@raw_face_comp p p n f (native_raw_simplex_identity p)) f)
≔ @ind_RawFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      @= (RawFaceCode p n) (@raw_face_comp p p n f (native_raw_simplex_identity p)) f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ ih : τ (@= (RawFaceCode p n) (@raw_face_comp p p n f (native_raw_simplex_identity p)) f),
      @eq_ap (RawFaceCode p n) (RawFaceCode p (succ n)) (λ h, @raw_face_skip p n h) _ _ ih)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ ih : τ (@= (RawFaceCode p n) (@raw_face_comp p p n f (native_raw_simplex_identity p)) f),
      @eq_ap (RawFaceCode p n) (RawFaceCode (succ p) (succ n)) (λ h, @raw_face_keep p n h) _ _ ih) p n f;
