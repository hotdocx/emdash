/*
  Native nerve construction and laws.
  Audited source: native_cube_public_decode_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_semicubical_face_action;

symbol CubeDecodeCompositionPath [p q n : τ Nat_grpd]
 (g : τ (CubeFaceCode q n)) (f : τ (CubeFaceCode p q)) : Grpd
≔ @= (RawCubeFaceCode p n)
    (@cube_face_code_raw p n (@cube_face_comp p q n g f))
    (@raw_cube_comp p q n (@cube_face_code_raw q n g) (@cube_face_code_raw p q f));

symbol cube_decode_composition_path_is_set [p q n : τ Nat_grpd]
 (g : τ (CubeFaceCode q n)) (f : τ (CubeFaceCode p q))
 : τ (IsSetGrpd (@CubeDecodeCompositionPath p q n g f))
≔ @is_trunc_path_same_level trunc_zero (RawCubeFaceCode p n) (@raw_cube_face_code_is_set p n)
    (@cube_face_code_raw p n (@cube_face_comp p q n g f))
    (@raw_cube_comp p q n (@cube_face_code_raw q n g) (@cube_face_code_raw p q f));

symbol cube_decode_composition_from_raw [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (CubeFaceCode p q))
 : τ (@CubeDecodeCompositionPath p q n (@trunc_intro trunc_zero (RawCubeFaceCode q n) g) f)
≔ @trunc_ind_ambient trunc_zero (RawCubeFaceCode p q)
    (λ f : τ (CubeFaceCode p q), @CubeDecodeCompositionPath p q n
      (@trunc_intro trunc_zero (RawCubeFaceCode q n) g) f)
    (λ f : τ (CubeFaceCode p q), @cube_decode_composition_path_is_set p q n
      (@trunc_intro trunc_zero (RawCubeFaceCode q n) g) f)
    (λ f : τ (RawCubeFaceCode p q), @eq_refl _ _) f;

symbol cube_decode_composition [p q n : τ Nat_grpd]
 (g : τ (CubeFaceCode q n)) (f : τ (CubeFaceCode p q))
 : τ (@CubeDecodeCompositionPath p q n g f)
≔ (@trunc_ind_ambient trunc_zero (RawCubeFaceCode q n)
    (λ g : τ (CubeFaceCode q n),
      @Pi_grpd (CubeFaceCode p q) (λ f : τ (CubeFaceCode p q), @CubeDecodeCompositionPath p q n g f))
    (λ g : τ (CubeFaceCode q n),
      @is_trunc_pi trunc_zero (CubeFaceCode p q)
        (λ f : τ (CubeFaceCode p q), @CubeDecodeCompositionPath p q n g f)
        (λ f : τ (CubeFaceCode p q), @cube_decode_composition_path_is_set p q n g f))
    (λ g : τ (RawCubeFaceCode q n), λ f : τ (CubeFaceCode p q), @cube_decode_composition_from_raw p q n g f)
    g) f;
