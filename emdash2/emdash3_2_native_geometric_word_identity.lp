/*
  Native nerve construction and laws.
  Audited source: native_geometric_word_identity.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_tensor_right_identity;
require open emdash.emdash3_2_semicubical_frames;

symbol native_raw_cube_identity (n : τ Nat_grpd) : τ (RawCubeFaceCode n n)
≔ @nat_elim (λ n : τ Nat_grpd, RawCubeFaceCode n n) raw_cube_nil
    (λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode n n), @raw_cube_keep n n f) n;

symbol native_public_identity_decode (n : τ Nat_grpd)
 : τ (@= (RawCubeFaceCode n n) (@cube_face_code_raw n n (cube_face_identity n)) (native_raw_cube_identity n))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (RawCubeFaceCode n n)
      (@cube_face_code_raw n n (cube_face_identity n)) (native_raw_cube_identity n))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (RawCubeFaceCode n n) (@cube_face_code_raw n n (cube_face_identity n)) (native_raw_cube_identity n)),
      @eq_trans _ _ _ _ (@cube_face_code_raw_keep_path n n (cube_face_identity n))
        (@eq_ap (RawCubeFaceCode n n) (RawCubeFaceCode (succ n) (succ n))
          (λ f : τ (RawCubeFaceCode n n), @raw_cube_keep n n f) _ _ p)) n;

symbol native_raw_identity_append (n : τ Nat_grpd)
 : τ (@= (RawCubeFaceCode (succ n) (succ n))
    (@raw_cube_append_keep n n (native_raw_cube_identity n)) (native_raw_cube_identity (succ n)))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (RawCubeFaceCode (succ n) (succ n))
      (@raw_cube_append_keep n n (native_raw_cube_identity n)) (native_raw_cube_identity (succ n)))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (RawCubeFaceCode (succ n) (succ n))
        (@raw_cube_append_keep n n (native_raw_cube_identity n)) (native_raw_cube_identity (succ n))),
      @eq_ap (RawCubeFaceCode (succ n) (succ n))
        (RawCubeFaceCode (succ (succ n)) (succ (succ n)))
        (λ f : τ (RawCubeFaceCode (succ n) (succ n)), @raw_cube_keep (succ n) (succ n) f) _ _ p) n;

symbol native_raw_identity_reverse (n : τ Nat_grpd)
 : τ (@= (RawCubeFaceCode n n) (@raw_cube_reverse n n (native_raw_cube_identity n)) (native_raw_cube_identity n))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (RawCubeFaceCode n n)
      (@raw_cube_reverse n n (native_raw_cube_identity n)) (native_raw_cube_identity n))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (RawCubeFaceCode n n) (@raw_cube_reverse n n (native_raw_cube_identity n)) (native_raw_cube_identity n)),
      @eq_trans _ _ _ _
        (@eq_ap (RawCubeFaceCode n n) (RawCubeFaceCode (succ n) (succ n))
          (λ f : τ (RawCubeFaceCode n n), @raw_cube_append_keep n n f) _ _ p)
        (native_raw_identity_append n)) n;

symbol native_geometric_keep_identity (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_shape_cat (succ n)) (nerve_geometric_shape_cat (succ n)))
    (native_geometric_keep_map n n (@id_func (nerve_geometric_shape_cat n)))
    (@id_func (nerve_geometric_shape_cat (succ n))))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (Functor (nerve_geometric_shape_cat (succ n)) (nerve_geometric_shape_cat (succ n)))
      (native_geometric_keep_map n n (@id_func (nerve_geometric_shape_cat n)))
      (@id_func (nerve_geometric_shape_cat (succ n))))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ _ : τ (@= (Functor (nerve_geometric_shape_cat (succ n)) (nerve_geometric_shape_cat (succ n)))
        (native_geometric_keep_map n n (@id_func (nerve_geometric_shape_cat n)))
        (@id_func (nerve_geometric_shape_cat (succ n)))),
      native_tensor_right_identity WalkingArrow_cat (nerve_geometric_shape_cat (succ n))) n;

symbol native_left_geometric_identity (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
    (@raw_left_geometric_face_shape n n (native_raw_cube_identity n)) (@id_func (nerve_geometric_shape_cat n)))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
      (@raw_left_geometric_face_shape n n (native_raw_cube_identity n)) (@id_func (nerve_geometric_shape_cat n)))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ p : τ (@= (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
        (@raw_left_geometric_face_shape n n (native_raw_cube_identity n)) (@id_func (nerve_geometric_shape_cat n))),
      @eq_trans _ _ _ _
        (@eq_ap (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
          (Functor (nerve_geometric_shape_cat (succ n)) (nerve_geometric_shape_cat (succ n)))
          (λ F, native_geometric_keep_map n n F) _ _ p)
        (native_geometric_keep_identity n)) n;

symbol geometric_cube_face_shape_identity (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
    (@geometric_cube_face_shape n n (cube_face_identity n)) (@id_func (nerve_geometric_shape_cat n)))
≔ @eq_trans _ _ _ _
    (@eq_ap (RawCubeFaceCode n n) (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
      (λ f : τ (RawCubeFaceCode n n), @raw_geometric_face_shape n n f) _ _ (native_public_identity_decode n))
    (@eq_trans _ _ _ _
      (@eq_ap (RawCubeFaceCode n n) (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
        (λ f : τ (RawCubeFaceCode n n), @raw_left_geometric_face_shape n n f) _ _ (native_raw_identity_reverse n))
      (native_left_geometric_identity n));

symbol geometric_cube_face_identity (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C n))
    (@geometric_cube_face_func C n n (cube_face_identity n)) (@id_func (nerve_geometric_cube_cat C n)))
≔ @eq_ap (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n))
    (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C n))
    (λ F, @oplax_precomp_func (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat n) C F)
    _ _ (geometric_cube_face_shape_identity n);
