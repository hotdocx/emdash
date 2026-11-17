/*
  Native nerve construction and laws.
  Audited source: native_cube_word_cases.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_semicubical_face_codes;

symbol CubeZeroMotive : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    Function_grpd (RawCubeFaceCode p zero) Grpd_grpd);

symbol CubeZeroCaseType (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @nat_elim (λ n : τ Nat_grpd, Function_grpd (RawCubeFaceCode p n) Grpd_grpd)
    (λ f : τ (RawCubeFaceCode p zero),
      @Pi_grpd CubeZeroMotive (λ P : τ CubeZeroMotive,
        Function_grpd (P zero raw_cube_nil) (P p f)))
    (λ n : τ Nat_grpd,
      λ _ : τ (Function_grpd (RawCubeFaceCode p n) Grpd_grpd),
      λ _ : τ (RawCubeFaceCode p (succ n)), Unit_grpd) n f;

symbol raw_cube_zero_case [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (CubeZeroCaseType p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), CubeZeroCaseType p n f)
    (λ P : τ CubeZeroMotive, λ z : τ (P zero raw_cube_nil), z)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ _ : τ (CubeZeroCaseType p n f), tt)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ _ : τ (CubeZeroCaseType p n f), tt)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ _ : τ (CubeZeroCaseType p n f), tt) p n f;

symbol raw_cube_zero_elim [p : τ Nat_grpd] (f : τ (RawCubeFaceCode p zero))
 (P : τ CubeZeroMotive) (z : τ (P zero raw_cube_nil)) : τ (P p f)
≔ @raw_cube_zero_case p zero f P z;

symbol CubeHeadMotive (n : τ Nat_grpd) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    Function_grpd (RawCubeFaceCode p (succ n)) Grpd_grpd);

symbol CubeHeadLeftCase (n : τ Nat_grpd) (P : τ (CubeHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p n) (λ f : τ (RawCubeFaceCode p n), P p (@raw_cube_left p n f)));

symbol CubeHeadRightCase (n : τ Nat_grpd) (P : τ (CubeHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p n) (λ f : τ (RawCubeFaceCode p n), P p (@raw_cube_right p n f)));

symbol CubeHeadKeepCase (n : τ Nat_grpd) (P : τ (CubeHeadMotive n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p n) (λ f : τ (RawCubeFaceCode p n), P (succ p) (@raw_cube_keep p n f)));

symbol CubeHeadCaseType (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @nat_elim (λ n : τ Nat_grpd, Function_grpd (RawCubeFaceCode p n) Grpd_grpd)
    (λ _ : τ (RawCubeFaceCode p zero), Unit_grpd)
    (λ n : τ Nat_grpd,
      λ _ : τ (Function_grpd (RawCubeFaceCode p n) Grpd_grpd),
      λ f : τ (RawCubeFaceCode p (succ n)),
        @Pi_grpd (CubeHeadMotive n) (λ P : τ (CubeHeadMotive n),
          Function_grpd (CubeHeadLeftCase n P)
            (Function_grpd (CubeHeadRightCase n P)
              (Function_grpd (CubeHeadKeepCase n P) (P p f))))) n f;

symbol raw_cube_head_case [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (CubeHeadCaseType p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), CubeHeadCaseType p n f)
    tt
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ _ : τ (CubeHeadCaseType p n f),
      λ P : τ (CubeHeadMotive n), λ l : τ (CubeHeadLeftCase n P),
      λ r : τ (CubeHeadRightCase n P), λ k : τ (CubeHeadKeepCase n P), l p f)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ _ : τ (CubeHeadCaseType p n f),
      λ P : τ (CubeHeadMotive n), λ l : τ (CubeHeadLeftCase n P),
      λ r : τ (CubeHeadRightCase n P), λ k : τ (CubeHeadKeepCase n P), r p f)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ _ : τ (CubeHeadCaseType p n f),
      λ P : τ (CubeHeadMotive n), λ l : τ (CubeHeadLeftCase n P),
      λ r : τ (CubeHeadRightCase n P), λ k : τ (CubeHeadKeepCase n P), k p f) p n f;

symbol raw_cube_head_elim [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p (succ n)))
 (P : τ (CubeHeadMotive n))
 (l : τ (CubeHeadLeftCase n P)) (r : τ (CubeHeadRightCase n P)) (k : τ (CubeHeadKeepCase n P))
 : τ (P p f)
≔ @raw_cube_head_case p (succ n) f P l r k;

// Actual zero-target consumer: no equality of dimension indices is supplied.
symbol raw_cube_zero_left_unit [p : τ Nat_grpd] (f : τ (RawCubeFaceCode p zero))
 : τ (@= (RawCubeFaceCode p zero) (@raw_cube_comp p zero zero raw_cube_nil f) f)
≔ @raw_cube_zero_elim p f
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @= (RawCubeFaceCode p zero) (@raw_cube_comp p zero zero raw_cube_nil f) f)
    (@eq_refl _ _);
