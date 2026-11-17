/*
  Native nerve construction and laws.
  Audited source: native_augmented_simplex_coherence.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_simplex_faces;

symbol NativeAugmentedIdentityLaw (C : Cat) (m : τ Nat_grpd) : Grpd
≔ @= (Functor (native_augmented_simplex_cat C m) (native_augmented_simplex_cat C m))
    (native_augmented_simplex_face_func C m m (face_identity m)) (@id_func (native_augmented_simplex_cat C m));

symbol native_augmented_identity (C : Cat) (m : τ Nat_grpd)
 : τ (NativeAugmentedIdentityLaw C m)
≔ @nat_elim (λ m : τ Nat_grpd, NativeAugmentedIdentityLaw C m)
    (@eq_refl _ _)
    (λ n : τ Nat_grpd, λ _ : τ (NativeAugmentedIdentityLaw C n), native_simplex_face_identity C n) m;

symbol NativeAugmentedCompositionPath (C : Cat) [p q n : τ Nat_grpd]
 (g : τ (FaceCode q n)) (f : τ (FaceCode p q)) : Grpd
≔ @= (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p))
    (native_augmented_simplex_face_func C p n (@face_comp p q n g f))
    (@comp_cat_fapp0 _ _ _ (native_augmented_simplex_face_func C p q f)
      (native_augmented_simplex_face_func C q n g));

symbol NativeAugmentedCompositionLaw (C : Cat) (p q n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (FaceCode q n) (λ g, @Pi_grpd (FaceCode p q)
    (λ f, @NativeAugmentedCompositionPath C p q n g f));

symbol native_augmented_composition (C : Cat) (p q n : τ Nat_grpd)
 : τ (NativeAugmentedCompositionLaw C p q n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ q : τ Nat_grpd,
      @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedCompositionLaw C p q n)))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (FaceCode q n), λ f : τ (FaceCode zero q),
      @nerve_terminal_valued_path (native_augmented_simplex_cat C n) _ _)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ q : τ Nat_grpd,
        @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedCompositionLaw C h q n))),
      λ q : τ Nat_grpd,
        @nat_elim
          (λ q : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedCompositionLaw C (succ h) q n))
          (λ n : τ Nat_grpd, λ g : τ (FaceCode zero n), λ f : τ (FaceCode (succ h) zero),
            @raw_simplex_nonempty_zero_elim h (@face_code_raw (succ h) zero f)
              (@NativeAugmentedCompositionPath C (succ h) zero n g f))
          (λ j : τ Nat_grpd,
            λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeAugmentedCompositionLaw C (succ h) j n)),
            λ n : τ Nat_grpd,
              @nat_elim (λ n : τ Nat_grpd, NativeAugmentedCompositionLaw C (succ h) (succ j) n)
                (λ g : τ (FaceCode (succ j) zero), λ f : τ (FaceCode (succ h) (succ j)),
                  @raw_simplex_nonempty_zero_elim j (@face_code_raw (succ j) zero g)
                    (@NativeAugmentedCompositionPath C (succ h) (succ j) zero g f))
                (λ k : τ Nat_grpd, λ _ : τ (NativeAugmentedCompositionLaw C (succ h) (succ j) k),
                  λ g : τ (FaceCode (succ j) (succ k)), λ f : τ (FaceCode (succ h) (succ j)),
                    @native_simplex_face_composition C h j k g f) n) q) p q n;

symbol GeometricAugmentedIdentityLaw (C : Cat) (m : τ Nat_grpd) : Grpd
≔ @= (Functor (geometric_augmented_simplex_cat C m) (geometric_augmented_simplex_cat C m))
    (geometric_augmented_simplex_face_func C m m (face_identity m)) (@id_func (geometric_augmented_simplex_cat C m));

symbol geometric_augmented_identity (C : Cat) (m : τ Nat_grpd)
 : τ (GeometricAugmentedIdentityLaw C m)
≔ @nat_elim (λ m : τ Nat_grpd, GeometricAugmentedIdentityLaw C m)
    (@eq_refl _ _)
    (λ n : τ Nat_grpd, λ _ : τ (GeometricAugmentedIdentityLaw C n), geometric_simplex_face_identity_path C n) m;

symbol GeometricAugmentedCompositionPath (C : Cat) [p q n : τ Nat_grpd]
 (g : τ (FaceCode q n)) (f : τ (FaceCode p q)) : Grpd
≔ @= (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p))
    (geometric_augmented_simplex_face_func C p n (@face_comp p q n g f))
    (@comp_cat_fapp0 _ _ _ (geometric_augmented_simplex_face_func C p q f)
      (geometric_augmented_simplex_face_func C q n g));

symbol GeometricAugmentedCompositionLaw (C : Cat) (p q n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (FaceCode q n) (λ g, @Pi_grpd (FaceCode p q)
    (λ f, @GeometricAugmentedCompositionPath C p q n g f));

symbol geometric_augmented_composition (C : Cat) (p q n : τ Nat_grpd)
 : τ (GeometricAugmentedCompositionLaw C p q n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ q : τ Nat_grpd,
      @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedCompositionLaw C p q n)))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (FaceCode q n), λ f : τ (FaceCode zero q),
      @native_empty_diagram_functor_path (geometric_augmented_simplex_cat C n) C _ _)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ q : τ Nat_grpd,
        @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedCompositionLaw C h q n))),
      λ q : τ Nat_grpd,
        @nat_elim
          (λ q : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedCompositionLaw C (succ h) q n))
          (λ n : τ Nat_grpd, λ g : τ (FaceCode zero n), λ f : τ (FaceCode (succ h) zero),
            @raw_simplex_nonempty_zero_elim h (@face_code_raw (succ h) zero f)
              (@GeometricAugmentedCompositionPath C (succ h) zero n g f))
          (λ j : τ Nat_grpd,
            λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricAugmentedCompositionLaw C (succ h) j n)),
            λ n : τ Nat_grpd,
              @nat_elim (λ n : τ Nat_grpd, GeometricAugmentedCompositionLaw C (succ h) (succ j) n)
                (λ g : τ (FaceCode (succ j) zero), λ f : τ (FaceCode (succ h) (succ j)),
                  @raw_simplex_nonempty_zero_elim j (@face_code_raw (succ j) zero g)
                    (@GeometricAugmentedCompositionPath C (succ h) (succ j) zero g f))
                (λ k : τ Nat_grpd, λ _ : τ (GeometricAugmentedCompositionLaw C (succ h) (succ j) k),
                  λ g : τ (FaceCode (succ j) (succ k)), λ f : τ (FaceCode (succ h) (succ j)),
                    @geometric_simplex_face_composition_path C h j k g f) n) q) p q n;
