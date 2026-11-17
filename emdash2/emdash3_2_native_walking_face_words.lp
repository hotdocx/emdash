/*
  Native nerve construction and laws.
  Audited source: native_walking_face_words.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_inherited_naturality;
require open emdash.emdash3_2_semicubical_nerve;

symbol raw_walking_cube_face_func [C : Cat] [p n : τ Nat_grpd]
 (f : τ (RawCubeFaceCode p n))
 : τ (Functor (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p))
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ _ : τ (RawCubeFaceCode p n),
      Functor (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p))
    (@id_func C)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (Functor (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p)),
        @comp_cat_fapp0 _ _ _ previous
          (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat C n) walking_arrow_src))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (Functor (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p)),
        @comp_cat_fapp0 _ _ _ previous
          (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat C n) walking_arrow_tgt))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (Functor (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p)),
        @nerve_oplax_postcomp_func WalkingArrow_cat (nerve_walking_cube_cat C n)
          (nerve_walking_cube_cat C p) previous)
    p n f;

// Readable projection of the original native action; no replacement lift.
symbol native_raw_cube_face_func [C : Cat] [p n : τ Nat_grpd]
 (f : τ (RawCubeFaceCode p n))
 : τ (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C p))
≔ sigma_Fst (@raw_cube_face_action C p n f);

symbol RawWalkingFaceDecodeLaw (C : Cat) (p n : τ Nat_grpd)
 (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (Functor (nerve_walking_cube_cat C n) (CubicalLevel_cat C p))
    (@comp_cat_fapp0 _ _ _ (@native_raw_cube_face_func C p n f) (nerve_walking_cube_decode C n))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C p) (@raw_walking_cube_face_func C p n f));

symbol raw_walking_face_decode_path [C : Cat] [p n : τ Nat_grpd]
 (f : τ (RawCubeFaceCode p n)) : τ (RawWalkingFaceDecodeLaw C p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      RawWalkingFaceDecodeLaw C p n f)
    (@eq_refl (Functor C C) (@id_func C))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawWalkingFaceDecodeLaw C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C n))
            (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ (@native_raw_cube_face_func C p n f) H)
            _ _ (native_walking_cube_source_decode_path C n))
          (@eq_ap (Functor (nerve_walking_cube_cat C n) (CubicalLevel_cat C p))
            (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat C n) walking_arrow_src))
            _ _ previous))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawWalkingFaceDecodeLaw C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C n))
            (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ (@native_raw_cube_face_func C p n f) H)
            _ _ (native_walking_cube_target_decode_path C n))
          (@eq_ap (Functor (nerve_walking_cube_cat C n) (CubicalLevel_cat C p))
            (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat C n) walking_arrow_tgt))
            _ _ previous))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (RawWalkingFaceDecodeLaw C p n f),
        @native_walking_lift_square_path
          (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p)
          (CubicalLevel_cat C n) (CubicalLevel_cat C p)
          (nerve_walking_cube_decode C n) (nerve_walking_cube_decode C p)
          (@native_raw_cube_face_func C p n f) (sigma_Snd (@raw_cube_face_action C p n f))
          (@raw_walking_cube_face_func C p n f) previous)
    p n f;

// Use the same existing public-code decoder as the native action.
symbol walking_cube_face_func [C : Cat] [p n : τ Nat_grpd]
 (f : τ (CubeFaceCode p n))
 : τ (Functor (nerve_walking_cube_cat C n) (nerve_walking_cube_cat C p))
≔ @raw_walking_cube_face_func C p n (@cube_face_code_raw p n f);

symbol walking_cube_face_decode_path [C : Cat] [p n : τ Nat_grpd]
 (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (nerve_walking_cube_cat C n) (CubicalLevel_cat C p))
    (@comp_cat_fapp0 _ _ _ (@cube_face_action_func C p n f) (nerve_walking_cube_decode C n))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C p) (@walking_cube_face_func C p n f)))
≔ @raw_walking_face_decode_path C p n (@cube_face_code_raw p n f);
