/*
  Native nerve construction and laws.
  Audited source: native_cube_word_reversal_coherence.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_word_reversal;

symbol RawCubeReverseAppend_left (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (RawCubeFaceCode p (succ n))
    (@raw_cube_reverse p (succ n) (@raw_cube_append_left p n f))
    (@raw_cube_left p n (@raw_cube_reverse p n f));

symbol raw_cube_reverse_append_left_path [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeReverseAppend_left p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), RawCubeReverseAppend_left p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_left p n f),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h : τ (RawCubeFaceCode p (succ n)), @raw_cube_append_left p (succ n) h)
          _ _ previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_left p n f),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h : τ (RawCubeFaceCode p (succ n)), @raw_cube_append_right p (succ n) h)
          _ _ previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_left p n f),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
          (λ h : τ (RawCubeFaceCode p (succ n)), @raw_cube_append_keep p (succ n) h)
          _ _ previous)
    p n f;

symbol RawCubeReverseAppend_right (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (RawCubeFaceCode p (succ n))
    (@raw_cube_reverse p (succ n) (@raw_cube_append_right p n f))
    (@raw_cube_right p n (@raw_cube_reverse p n f));

symbol raw_cube_reverse_append_right_path [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeReverseAppend_right p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), RawCubeReverseAppend_right p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_right p n f),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h : τ (RawCubeFaceCode p (succ n)), @raw_cube_append_left p (succ n) h)
          _ _ previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_right p n f),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode p (succ (succ n)))
          (λ h : τ (RawCubeFaceCode p (succ n)), @raw_cube_append_right p (succ n) h)
          _ _ previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_right p n f),
        @eq_ap (RawCubeFaceCode p (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
          (λ h : τ (RawCubeFaceCode p (succ n)), @raw_cube_append_keep p (succ n) h)
          _ _ previous)
    p n f;

symbol RawCubeReverseAppend_keep (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (RawCubeFaceCode (succ p) (succ n))
    (@raw_cube_reverse (succ p) (succ n) (@raw_cube_append_keep p n f))
    (@raw_cube_keep p n (@raw_cube_reverse p n f));

symbol raw_cube_reverse_append_keep_path [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeReverseAppend_keep p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), RawCubeReverseAppend_keep p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_keep p n f),
        @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
          (λ h : τ (RawCubeFaceCode (succ p) (succ n)), @raw_cube_append_left (succ p) (succ n) h)
          _ _ previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_keep p n f),
        @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ p) (succ (succ n)))
          (λ h : τ (RawCubeFaceCode (succ p) (succ n)), @raw_cube_append_right (succ p) (succ n) h)
          _ _ previous)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseAppend_keep p n f),
        @eq_ap (RawCubeFaceCode (succ p) (succ n)) (RawCubeFaceCode (succ (succ p)) (succ (succ n)))
          (λ h : τ (RawCubeFaceCode (succ p) (succ n)), @raw_cube_append_keep (succ p) (succ n) h)
          _ _ previous)
    p n f;

symbol RawCubeReverseInvolution (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (RawCubeFaceCode p n) (@raw_cube_reverse p n (@raw_cube_reverse p n f)) f;

symbol raw_cube_reverse_involution [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (RawCubeReverseInvolution p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), RawCubeReverseInvolution p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseInvolution p n f),
        @eq_trans _ _ _ _
          (@raw_cube_reverse_append_left_path p n (@raw_cube_reverse p n f))
          (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode p (succ n))
            (λ h : τ (RawCubeFaceCode p n), @raw_cube_left p n h) _ _ previous))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseInvolution p n f),
        @eq_trans _ _ _ _
          (@raw_cube_reverse_append_right_path p n (@raw_cube_reverse p n f))
          (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode p (succ n))
            (λ h : τ (RawCubeFaceCode p n), @raw_cube_right p n h) _ _ previous))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawCubeReverseInvolution p n f),
        @eq_trans _ _ _ _
          (@raw_cube_reverse_append_keep_path p n (@raw_cube_reverse p n f))
          (@eq_ap (RawCubeFaceCode p n) (RawCubeFaceCode (succ p) (succ n))
            (λ h : τ (RawCubeFaceCode p n), @raw_cube_keep p n h) _ _ previous))
    p n f;
