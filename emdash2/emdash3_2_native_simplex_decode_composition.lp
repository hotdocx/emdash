/*
  Native nerve construction and laws.
  Audited source: native_simplex_decode_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_face_realization;

symbol SimplexDecodeCompositionPath [p q n : τ Nat_grpd]
 (g : τ (FaceCode q n)) (f : τ (FaceCode p q)) : Grpd
≔ @= (RawFaceCode p n)
    (@face_code_raw p n (@face_comp p q n g f))
    (@raw_face_comp p q n (@face_code_raw q n g) (@face_code_raw p q f));

symbol simplex_decode_composition_path_is_set [p q n : τ Nat_grpd]
 (g : τ (FaceCode q n)) (f : τ (FaceCode p q))
 : τ (IsSetGrpd (@SimplexDecodeCompositionPath p q n g f))
≔ @is_trunc_path_same_level trunc_zero (RawFaceCode p n) (@raw_face_code_is_set p n)
    (@face_code_raw p n (@face_comp p q n g f))
    (@raw_face_comp p q n (@face_code_raw q n g) (@face_code_raw p q f));

symbol simplex_decode_composition_from_raw [p q n : τ Nat_grpd]
 (g : τ (RawFaceCode q n)) (f : τ (FaceCode p q))
 : τ (@SimplexDecodeCompositionPath p q n (@trunc_intro trunc_zero (RawFaceCode q n) g) f)
≔ @trunc_ind_ambient trunc_zero (RawFaceCode p q)
    (λ f : τ (FaceCode p q), @SimplexDecodeCompositionPath p q n
      (@trunc_intro trunc_zero (RawFaceCode q n) g) f)
    (λ f : τ (FaceCode p q), @simplex_decode_composition_path_is_set p q n
      (@trunc_intro trunc_zero (RawFaceCode q n) g) f)
    (λ f : τ (RawFaceCode p q), @eq_refl _ _) f;

symbol simplex_decode_composition [p q n : τ Nat_grpd]
 (g : τ (FaceCode q n)) (f : τ (FaceCode p q))
 : τ (@SimplexDecodeCompositionPath p q n g f)
≔ (@trunc_ind_ambient trunc_zero (RawFaceCode q n)
    (λ g : τ (FaceCode q n),
      @Pi_grpd (FaceCode p q) (λ f : τ (FaceCode p q), @SimplexDecodeCompositionPath p q n g f))
    (λ g : τ (FaceCode q n),
      @is_trunc_pi trunc_zero (FaceCode p q)
        (λ f : τ (FaceCode p q), @SimplexDecodeCompositionPath p q n g f)
        (λ f : τ (FaceCode p q), @simplex_decode_composition_path_is_set p q n g f))
    (λ g : τ (RawFaceCode q n), λ f : τ (FaceCode p q), @simplex_decode_composition_from_raw p q n g f)
    g) f;
