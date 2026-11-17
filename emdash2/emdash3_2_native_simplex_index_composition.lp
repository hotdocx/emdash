/*
  Native nerve construction and laws.
  Audited source: native_simplex_index_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_semisimplicial_index;

symbol semi_delta_plus_comp_from_raw_path
  [p q n : τ Nat_grpd]
  (g : τ (@RawFaceCode q n))
  (f : τ (@FaceCode p q))
  : τ (@=
      (@FaceCode p n)
      (@face_comp
        p q n
        (@trunc_intro trunc_zero (@RawFaceCode q n) g)
        f)
      (@comp_fapp0
        SemiDeltaPlus_cat p q n
        (@trunc_intro trunc_zero (@RawFaceCode q n) g)
        f))
≔ @trunc_ind_ambient
    trunc_zero
    (@RawFaceCode p q)
    (λ f0 : τ (@FaceCode p q),
      @=
        (@FaceCode p n)
        (@face_comp
          p q n
          (@trunc_intro trunc_zero (@RawFaceCode q n) g)
          f0)
        (@comp_fapp0
          SemiDeltaPlus_cat p q n
          (@trunc_intro trunc_zero (@RawFaceCode q n) g)
          f0))
    (λ f0 : τ (@FaceCode p q),
      @is_trunc_path_same_level
        trunc_zero
        (@FaceCode p n)
        (@face_code_is_set p n)
        (@face_comp
          p q n
          (@trunc_intro trunc_zero (@RawFaceCode q n) g)
          f0)
        (@comp_fapp0
          SemiDeltaPlus_cat p q n
          (@trunc_intro trunc_zero (@RawFaceCode q n) g)
          f0))
    (λ raw : τ (@RawFaceCode p q),
      @eq_refl
        (@FaceCode p n)
        (@face_comp
          p q n
          (@trunc_intro trunc_zero (@RawFaceCode q n) g)
          (@trunc_intro trunc_zero (@RawFaceCode p q) raw)))
    f;

// The named public substitution agrees propositionally with arbitrary
// categorical composition; no broad runtime fold is installed.
symbol semi_delta_plus_comp_public_path
  [p q n : τ Nat_grpd]
  (g : τ (@FaceCode q n))
  (f : τ (@FaceCode p q))
  : τ (@=
      (@FaceCode p n)
      (@face_comp p q n g f)
      (@comp_fapp0 SemiDeltaPlus_cat p q n g f))
≔ (@trunc_ind_ambient
      trunc_zero
      (@RawFaceCode q n)
      (λ g0 : τ (@FaceCode q n),
        @Pi_grpd
          (@FaceCode p q)
          (λ f0 : τ (@FaceCode p q),
            @=
              (@FaceCode p n)
              (@face_comp p q n g0 f0)
              (@comp_fapp0 SemiDeltaPlus_cat p q n g0 f0)))
      (λ g0 : τ (@FaceCode q n),
        @is_trunc_pi
          trunc_zero
          (@FaceCode p q)
          (λ f0 : τ (@FaceCode p q),
            @=
              (@FaceCode p n)
              (@face_comp p q n g0 f0)
              (@comp_fapp0 SemiDeltaPlus_cat p q n g0 f0))
          (λ f0 : τ (@FaceCode p q),
            @is_trunc_path_same_level
              trunc_zero
              (@FaceCode p n)
              (@face_code_is_set p n)
              (@face_comp p q n g0 f0)
              (@comp_fapp0 SemiDeltaPlus_cat p q n g0 f0)))
      (λ raw : τ (@RawFaceCode q n),
        λ f0 : τ (@FaceCode p q),
          @semi_delta_plus_comp_from_raw_path p q n raw f0)
      g) f;
