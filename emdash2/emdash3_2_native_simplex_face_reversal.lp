/*
  Native nerve construction and laws.
  Audited source: native_simplex_face_reversal.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_face_realization;

symbol raw_simplex_append_skip [p n : τ Nat_grpd] (f : τ (RawFaceCode p n))
 : τ (RawFaceCode p (succ n))
≔ @ind_RawFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawFaceCode p n),
      RawFaceCode p (succ n))
    (@raw_face_skip zero zero raw_face_nil)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ previous : τ (RawFaceCode p (succ n)),
        @raw_face_skip p (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ previous : τ (RawFaceCode p (succ n)),
        @raw_face_keep p (succ n) previous)
    p n f;

symbol raw_simplex_append_keep [p n : τ Nat_grpd] (f : τ (RawFaceCode p n))
 : τ (RawFaceCode (succ p) (succ n))
≔ @ind_RawFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawFaceCode p n),
      RawFaceCode (succ p) (succ n))
    (@raw_face_keep zero zero raw_face_nil)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ previous : τ (RawFaceCode (succ p) (succ n)),
        @raw_face_skip (succ p) (succ n) previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ previous : τ (RawFaceCode (succ p) (succ n)),
        @raw_face_keep (succ p) (succ n) previous)
    p n f;

symbol raw_simplex_reverse [p n : τ Nat_grpd] (f : τ (RawFaceCode p n))
 : τ (RawFaceCode p n)
≔ @ind_RawFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawFaceCode p n), RawFaceCode p n)
    raw_face_nil
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ previous : τ (RawFaceCode p n), @raw_simplex_append_skip p n previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawFaceCode p n),
      λ previous : τ (RawFaceCode p n), @raw_simplex_append_keep p n previous)
    p n f;
