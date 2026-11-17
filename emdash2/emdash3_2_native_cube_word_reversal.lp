/*
  Native nerve construction and laws.
  Audited source: native_cube_word_reversal.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_semicubical_face_codes;

symbol raw_cube_append_left [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeFaceCode p (succ n))
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n),
      RawCubeFaceCode p (succ n))
    (@raw_cube_left zero zero raw_cube_nil)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p (succ n)),
        @raw_cube_left p (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p (succ n)),
        @raw_cube_right p (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p (succ n)),
        @raw_cube_keep p (succ n) previous)
    p n f;

symbol raw_cube_append_right [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeFaceCode p (succ n))
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n),
      RawCubeFaceCode p (succ n))
    (@raw_cube_right zero zero raw_cube_nil)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p (succ n)),
        @raw_cube_left p (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p (succ n)),
        @raw_cube_right p (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p (succ n)),
        @raw_cube_keep p (succ n) previous)
    p n f;

symbol raw_cube_append_keep [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeFaceCode (succ p) (succ n))
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n),
      RawCubeFaceCode (succ p) (succ n))
    (@raw_cube_keep zero zero raw_cube_nil)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode (succ p) (succ n)),
        @raw_cube_left (succ p) (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode (succ p) (succ n)),
        @raw_cube_right (succ p) (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode (succ p) (succ n)),
        @raw_cube_keep (succ p) (succ n) previous)
    p n f;

symbol raw_cube_reverse [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeFaceCode p n)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n), RawCubeFaceCode p n)
    raw_cube_nil
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p n), @raw_cube_append_left p n previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p n), @raw_cube_append_right p n previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeFaceCode p n), @raw_cube_append_keep p n previous)
    p n f;
