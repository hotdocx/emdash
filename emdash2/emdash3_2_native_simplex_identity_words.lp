/*
  Native nerve construction and laws.
  Audited source: native_simplex_identity_words.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_face_recursion;
require open emdash.emdash3_2_native_simplex_face_reversal;

symbol simplex_face_code_raw_keep_path
  [p n : τ Nat_grpd]
  (f : τ (@FaceCode p n))
  : τ (@=
      (@RawFaceCode (succ p) (succ n))
      (@face_code_raw
        (succ p) (succ n) (@face_keep p n f))
      (@raw_face_keep p n (@face_code_raw p n f)))
≔ @trunc_ind_ambient
    trunc_zero
    (@RawFaceCode p n)
    (λ f0 : τ (@FaceCode p n),
      @=
        (@RawFaceCode (succ p) (succ n))
        (@face_code_raw
          (succ p) (succ n) (@face_keep p n f0))
        (@raw_face_keep p n (@face_code_raw p n f0)))
    (λ f0 : τ (@FaceCode p n),
      @is_trunc_path_same_level
        trunc_zero
        (@RawFaceCode (succ p) (succ n))
        (@raw_face_code_is_set (succ p) (succ n))
        (@face_code_raw
          (succ p) (succ n) (@face_keep p n f0))
        (@raw_face_keep p n (@face_code_raw p n f0)))
    (λ raw : τ (@RawFaceCode p n),
      @eq_refl
        (@RawFaceCode (succ p) (succ n))
        (@raw_face_keep p n raw))
    f;

symbol native_raw_simplex_identity (n : τ Nat_grpd) : τ (RawFaceCode n n)
≔ @nat_elim (λ n : τ Nat_grpd, RawFaceCode n n) raw_face_nil
    (λ n : τ Nat_grpd, λ f : τ (RawFaceCode n n), @raw_face_keep n n f) n;

symbol native_simplex_public_identity_decode (n : τ Nat_grpd)
 : τ (@= (RawFaceCode n n) (@face_code_raw n n (face_identity n)) (native_raw_simplex_identity n))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (RawFaceCode n n)
      (@face_code_raw n n (face_identity n)) (native_raw_simplex_identity n))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (RawFaceCode n n) (@face_code_raw n n (face_identity n)) (native_raw_simplex_identity n)),
      @eq_trans _ _ _ _ (@simplex_face_code_raw_keep_path n n (face_identity n))
        (@eq_ap (RawFaceCode n n) (RawFaceCode (succ n) (succ n))
          (λ f : τ (RawFaceCode n n), @raw_face_keep n n f) _ _ p)) n;

symbol native_simplex_raw_identity_append (n : τ Nat_grpd)
 : τ (@= (RawFaceCode (succ n) (succ n))
    (@raw_simplex_append_keep n n (native_raw_simplex_identity n)) (native_raw_simplex_identity (succ n)))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (RawFaceCode (succ n) (succ n))
      (@raw_simplex_append_keep n n (native_raw_simplex_identity n)) (native_raw_simplex_identity (succ n)))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (RawFaceCode (succ n) (succ n))
        (@raw_simplex_append_keep n n (native_raw_simplex_identity n)) (native_raw_simplex_identity (succ n))),
      @eq_ap (RawFaceCode (succ n) (succ n))
        (RawFaceCode (succ (succ n)) (succ (succ n)))
        (λ f : τ (RawFaceCode (succ n) (succ n)), @raw_face_keep (succ n) (succ n) f) _ _ p) n;

symbol native_simplex_raw_identity_reverse (n : τ Nat_grpd)
 : τ (@= (RawFaceCode n n) (@raw_simplex_reverse n n (native_raw_simplex_identity n)) (native_raw_simplex_identity n))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (RawFaceCode n n)
      (@raw_simplex_reverse n n (native_raw_simplex_identity n)) (native_raw_simplex_identity n))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (RawFaceCode n n) (@raw_simplex_reverse n n (native_raw_simplex_identity n)) (native_raw_simplex_identity n)),
      @eq_trans _ _ _ _
        (@eq_ap (RawFaceCode n n) (RawFaceCode (succ n) (succ n))
          (λ f : τ (RawFaceCode n n), @raw_simplex_append_keep n n f) _ _ p)
        (native_simplex_raw_identity_append n)) n;
