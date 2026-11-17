/*
  Native nerve construction and laws.
  Audited source: native_simplex_raw_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_simplex_face_endpoint_laws;
require open emdash.emdash3_2_native_simplex_word_cases;

symbol RawNativeSimplexCompositionPath [p q n : τ Nat_grpd]
 (g : τ (RawFaceCode (succ q) (succ n)))
 (f : τ (RawFaceCode (succ p) (succ q))) : Grpd
≔ @= (NativeFaceCoeff p n)
    (@raw_prefix_native_simplex_face_coeff p n (@raw_face_comp (succ p) (succ q) (succ n) g f))
    (@comp_fapp0 NativeFaceCoefficient_cat (native_simplex_coeff n) (native_simplex_coeff q) (native_simplex_coeff p)
      (@raw_prefix_native_simplex_face_coeff p q f) (@raw_prefix_native_simplex_face_coeff q n g));

symbol RawNativeSimplexCompositionLaw [q n : τ Nat_grpd]
 (g : τ (RawFaceCode (succ q) (succ n))) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawFaceCode (succ p) (succ q)) (λ f, @RawNativeSimplexCompositionPath p q n g f));

symbol native_raw_prefix_simplex_composition [q n : τ Nat_grpd]
 (g : τ (RawFaceCode (succ q) (succ n))) : τ (@RawNativeSimplexCompositionLaw q n g)
≔ @raw_simplex_positive_ind
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode (succ q) (succ n)),
      @RawNativeSimplexCompositionLaw q n g)
    (λ n : τ Nat_grpd, λ e : τ (RawFaceCode zero n),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ zero)),
      @raw_simplex_one_vertex_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ zero)),
          @RawNativeSimplexCompositionPath p zero n (@raw_face_keep zero n e) f)
        (@eq_ap (RawFaceCode (succ zero) (succ n)) (NativeFaceCoeff zero n)
          (λ k : τ (RawFaceCode (succ zero) (succ n)), @raw_prefix_native_simplex_face_coeff zero n k)
          _ _ (@raw_simplex_comp_identity_right (succ zero) (succ n) (@raw_face_keep zero n e))))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode (succ q) (succ n)),
      λ ih : τ (@RawNativeSimplexCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ q)),
      @eq_trans _ _ _ _
        (@eq_ap (NativeFaceCoeff p n) (NativeFaceCoeff p (succ n))
          (λ V : τ (NativeFaceCoeff p n),
            @comp_fapp0 NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (native_simplex_coeff n) (native_simplex_coeff p)
              V (native_simplex_drop_first_coeff n)) _ _ (ih p f))
        (@eq_sym _ _ _
          (@comp_assoc NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (native_simplex_coeff n)
            (native_simplex_coeff q) (native_simplex_coeff p)
            (@raw_prefix_native_simplex_face_coeff p q f) (@raw_prefix_native_simplex_face_coeff q n g)
            (native_simplex_drop_first_coeff n))))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawFaceCode (succ q) (succ n)),
      λ ih : τ (@RawNativeSimplexCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ (succ q))),
      @raw_simplex_positive_head_elim p (succ q) f
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ (succ q))),
          @RawNativeSimplexCompositionPath p (succ q) (succ n) (@raw_face_keep (succ q) (succ n) g) f)
        (λ p : τ Nat_grpd, λ f : τ (RawFaceCode (succ p) (succ q)),
          @eq_trans _ _ _ _
            (@eq_ap (NativeFaceCoeff p n) (NativeFaceCoeff p (succ n))
              (λ V : τ (NativeFaceCoeff p n),
                @comp_fapp0 NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (native_simplex_coeff n) (native_simplex_coeff p)
                  V (native_simplex_drop_first_coeff n)) _ _ (ih p f))
            (@eq_trans _ _ _ _
              (@eq_sym _ _ _
                (@comp_assoc NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (native_simplex_coeff n)
                  (native_simplex_coeff q) (native_simplex_coeff p)
                  (@raw_prefix_native_simplex_face_coeff p q f) (@raw_prefix_native_simplex_face_coeff q n g)
                  (native_simplex_drop_first_coeff n)))
              (@eq_trans _ _ _ _
                (@eq_ap (NativeFaceCoeff q (succ n)) (NativeFaceCoeff p (succ n))
                  (λ V : τ (NativeFaceCoeff q (succ n)),
                    @comp_fapp0 NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (native_simplex_coeff q) (native_simplex_coeff p)
                      (@raw_prefix_native_simplex_face_coeff p q f) V)
                  _ _ (@eq_sym _ _ _ (native_simplex_drop_keep q n (@raw_prefix_native_simplex_face_coeff q n g))))
                (@comp_assoc NativeFaceCoefficient_cat (native_simplex_coeff (succ n)) (native_simplex_coeff (succ q))
                  (native_simplex_coeff q) (native_simplex_coeff p)
                  (@raw_prefix_native_simplex_face_coeff p q f) (native_simplex_drop_first_coeff q)
                  (native_simplex_keep_coeff q n (@raw_prefix_native_simplex_face_coeff q n g))))))
        (@nat_elim
          (λ r : τ Nat_grpd, @Pi_grpd (RawFaceCode r (succ q))
            (λ f, @RawNativeSimplexCompositionPath r (succ q) (succ n)
              (@raw_face_keep (succ q) (succ n) g) (@raw_face_keep r (succ q) f)))
          (λ f : τ (RawFaceCode zero (succ q)),
            @eq_sym _ _ _ (native_simplex_apex_keep q n (@raw_prefix_native_simplex_face_coeff q n g)))
          (λ r : τ Nat_grpd,
            λ _ : τ (@Pi_grpd (RawFaceCode r (succ q))
              (λ f, @RawNativeSimplexCompositionPath r (succ q) (succ n)
                (@raw_face_keep (succ q) (succ n) g) (@raw_face_keep r (succ q) f))),
            λ f : τ (RawFaceCode (succ r) (succ q)),
            @eq_trans _ _ _ _
              (@eq_ap (NativeFaceCoeff r n) (NativeFaceCoeff (succ r) (succ n))
                (λ V : τ (NativeFaceCoeff r n), native_simplex_keep_coeff r n V) _ _ (ih r f))
              (@eq_sym _ _ _ (native_simplex_keep_composition r q n
                (@raw_prefix_native_simplex_face_coeff q n g) (@raw_prefix_native_simplex_face_coeff r q f))))))
    q n g;
