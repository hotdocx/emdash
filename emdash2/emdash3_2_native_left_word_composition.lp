/*
  Native nerve construction and laws.
  Audited source: native_left_word_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_endpoint_laws;

symbol GeometricKeepPositiveLaw (p q n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ q)))
    (λ F, @Pi_grpd (Functor (nerve_geometric_shape_cat (succ q)) (nerve_geometric_shape_cat (succ n)))
      (λ G, @= (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ (succ n))))
        (@comp_cat_fapp0 _ _ _ (native_geometric_keep_map (succ q) (succ n) G)
          (native_geometric_keep_map p (succ q) F))
        (native_geometric_keep_map p (succ n) (@comp_cat_fapp0 _ _ _ G F))));

// Includes a point source; only the middle and target are positive here.
symbol native_geometric_keep_positive_composition (p q n : τ Nat_grpd)
 : τ (GeometricKeepPositiveLaw p q n)
≔ @nat_elim (λ p : τ Nat_grpd, GeometricKeepPositiveLaw p q n)
    (λ F : τ (Functor Terminal_cat (nerve_geometric_shape_cat (succ q))),
      λ G : τ (Functor (nerve_geometric_shape_cat (succ q)) (nerve_geometric_shape_cat (succ n))),
        @native_tensor_second_axis_naturality WalkingArrow_cat
          (nerve_geometric_shape_cat (succ q)) (nerve_geometric_shape_cat (succ n))
          G (fapp0 F Terminal_obj))
    (λ p : τ Nat_grpd, λ _ : τ (GeometricKeepPositiveLaw p q n),
      λ F : τ (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ q))),
      λ G : τ (Functor (nerve_geometric_shape_cat (succ q)) (nerve_geometric_shape_cat (succ n))),
        @native_tensor_right_composition WalkingArrow_cat
          (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ q))
          (nerve_geometric_shape_cat (succ n)) F G) p;

symbol RawGeometricKeepPath [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n)))
    (@comp_cat_fapp0 _ _ _ (native_geometric_keep_map q n (@raw_left_geometric_face_shape q n g))
      (native_geometric_keep_map p q (@raw_left_geometric_face_shape p q f)))
    (native_geometric_keep_map p n
      (@comp_cat_fapp0 _ _ _ (@raw_left_geometric_face_shape q n g) (@raw_left_geometric_face_shape p q f)));

symbol RawGeometricKeepLawAt (q n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (RawCubeFaceCode q n) (λ g,
    @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
      @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawGeometricKeepPath p q n g f)));

symbol RawGeometricKeepLaw (n : τ Nat_grpd) : Grpd
≔ @Pi_grpd Nat_grpd (λ q : τ Nat_grpd, RawGeometricKeepLawAt q n);

// Zero-target case analysis enforces the code's own indices internally.
// No dimension-equality evidence enters either geometric operation.
symbol native_raw_geometric_keep_composition (n : τ Nat_grpd) : τ (RawGeometricKeepLaw n)
≔ @nat_elim RawGeometricKeepLaw
    (λ q : τ Nat_grpd, λ g : τ (RawCubeFaceCode q zero),
      @raw_cube_zero_elim q g
        (λ q : τ Nat_grpd, λ g : τ (RawCubeFaceCode q zero),
          @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
            @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawGeometricKeepPath p q zero g f)))
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
          @raw_cube_zero_elim p f
            (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawGeometricKeepPath p zero zero raw_cube_nil f)
            (@eq_refl _ _)))
    (λ n : τ Nat_grpd, λ _ : τ (RawGeometricKeepLaw n),
      λ q : τ Nat_grpd,
        @nat_elim (λ q : τ Nat_grpd, RawGeometricKeepLawAt q (succ n))
          (λ g : τ (RawCubeFaceCode zero (succ n)),
            λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
              @raw_cube_zero_elim p f
                (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero), @RawGeometricKeepPath p zero (succ n) g f)
                (@eq_refl _ _))
          (λ q : τ Nat_grpd, λ _ : τ (RawGeometricKeepLawAt q (succ n)),
            λ g : τ (RawCubeFaceCode (succ q) (succ n)),
            λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
              native_geometric_keep_positive_composition p q n
                (@raw_left_geometric_face_shape p (succ q) f)
                (@raw_left_geometric_face_shape (succ q) (succ n) g)) q) n;

symbol RawGeometricCompositionPath [p q n : τ Nat_grpd]
 (g : τ (RawCubeFaceCode q n)) (f : τ (RawCubeFaceCode p q)) : Grpd
≔ @= (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
    (@raw_left_geometric_face_shape p n (@raw_cube_comp p q n g f))
    (@comp_cat_fapp0 _ _ _ (@raw_left_geometric_face_shape q n g) (@raw_left_geometric_face_shape p q f));

symbol RawGeometricCompositionLaw [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n)) : Grpd
≔ @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
    @Pi_grpd (RawCubeFaceCode p q) (λ f, @RawGeometricCompositionPath p q n g f));

symbol native_raw_left_geometric_composition [q n : τ Nat_grpd] (g : τ (RawCubeFaceCode q n))
 : τ (@RawGeometricCompositionLaw q n g)
≔ @ind_RawCubeFaceCodeData
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n), @RawGeometricCompositionLaw q n g)
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @eq_ap (RawCubeFaceCode p zero) (Functor (nerve_geometric_shape_cat p) Terminal_cat)
        (λ h, @raw_left_geometric_face_shape p zero h) _ _ (@raw_cube_zero_left_unit p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawGeometricCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
          (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
          (λ H, @comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n walking_arrow_src) H)
          _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawGeometricCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
        @eq_ap (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
          (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
          (λ H, @comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n walking_arrow_tgt) H)
          _ _ (ih p f))
    (λ q : τ Nat_grpd, λ n : τ Nat_grpd, λ g : τ (RawCubeFaceCode q n),
      λ ih : τ (@RawGeometricCompositionLaw q n g),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
        @raw_cube_head_elim p q f
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ q)),
            @RawGeometricCompositionPath p (succ q) (succ n) (@raw_cube_keep q n g) f)
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
                (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
                (λ H, @comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n walking_arrow_src) H)
                _ _ (ih p f))
              (@eq_ap (Functor (nerve_geometric_shape_cat q) (nerve_geometric_shape_cat (succ n)))
                (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
                (λ H, @comp_cat_fapp0 _ _ _ H (@raw_left_geometric_face_shape p q f))
                _ _ (@eq_sym _ _ _ (native_geometric_endpoint_naturality q n
                  (@raw_left_geometric_face_shape q n g) walking_arrow_src))))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
                (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
                (λ H, @comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n walking_arrow_tgt) H)
                _ _ (ih p f))
              (@eq_ap (Functor (nerve_geometric_shape_cat q) (nerve_geometric_shape_cat (succ n)))
                (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
                (λ H, @comp_cat_fapp0 _ _ _ H (@raw_left_geometric_face_shape p q f))
                _ _ (@eq_sym _ _ _ (native_geometric_endpoint_naturality q n
                  (@raw_left_geometric_face_shape q n g) walking_arrow_tgt))))
          (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p q),
            @eq_trans _ _ _ _
              (@eq_ap (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
                (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n)))
                (λ H, native_geometric_keep_map p n H) _ _ (ih p f))
              (@eq_sym _ _ _ (native_raw_geometric_keep_composition n q g p f)))) q n g;
