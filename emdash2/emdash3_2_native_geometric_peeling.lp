/*
  Native nerve construction and laws.
  Audited source: native_geometric_peeling.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_left_curry_first_axis;
require open emdash.emdash3_2_omega_equiv_inverse_square;

symbol native_geometric_zero_target [C D : Cat] (F : τ (Functor C D))
 : τ (@= (Functor C (nerve_geometric_zero_cat D))
    (@comp_cat_fapp0 _ _ _ (@nerve_oplax_postcomp_func Terminal_cat C D F) (nerve_geometric_zero_encode C))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_zero_encode D) F))
≔ @eq_sym _ _ _
    (@omega_equiv_inverse_square_path Cat_cat (nerve_geometric_zero_cat C) C (nerve_geometric_zero_cat D) D
      (@nerve_oplax_postcomp_func Terminal_cat C D F) F
      (nerve_geometric_zero_decode C) (nerve_geometric_zero_decode D)
      (nerve_geometric_zero_equivalence C) (nerve_geometric_zero_equivalence D)
      (@nerve_oplax_eval_postcomp_path Terminal_cat C D Terminal_obj F));

symbol native_terminal_source_functor_path [A : Cat] (F : τ (Functor Terminal_cat A))
 : τ (@= (Functor Terminal_cat A) F (@Const_func Terminal_cat A (fapp0 F Terminal_obj)))
≔ @eq_sym _ _ _
    (@eq_ap (Functor (Functor_cat Terminal_cat A) (Functor_cat Terminal_cat A))
      (Functor Terminal_cat A) (λ H, fapp0 H F) _ _ (nerve_terminal_mapping_eta A));

symbol native_oplax_constant_precompose [A C : Cat] (a : τ (Obj A))
 : τ (@= (Functor (Functor_oplax_cat A C) (nerve_geometric_zero_cat C))
    (@oplax_precomp_func Terminal_cat A C (@Const_func Terminal_cat A a))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_zero_encode C) (@diagram_oplax_evaluation_at_func A C a)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_cat (OddDual_cat A) (OddDual_cat C))
        (Functor_cat (OddDual_cat Terminal_cat) (OddDual_cat C)))
      (Functor (Functor_oplax_cat A C) (nerve_geometric_zero_cat C))
      (λ H, @OddDual_func _ _ H) _ _
      (@nerve_constant_precomposition (OddDual_cat Terminal_cat) (OddDual_cat A) (OddDual_cat C) a))
    (@nerve_odd_comp_path _ _ _ (@fapp0_func (OddDual_cat A) (OddDual_cat C) a)
      (@comp_cat_fapp0 _ _ _ (Functor_cart_include (OddDual_cat Terminal_cat) (OddDual_cat C))
        (@Const_func_func (OddDual_cat Terminal_cat) (OddDual_cat C))));

symbol native_oplax_terminal_precompose [A C : Cat] (F : τ (Functor Terminal_cat A))
 : τ (@= (Functor (Functor_oplax_cat A C) (nerve_geometric_zero_cat C))
    (@oplax_precomp_func Terminal_cat A C F)
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_zero_encode C)
      (@diagram_oplax_evaluation_at_func A C (fapp0 F Terminal_obj))))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor Terminal_cat A)
      (Functor (Functor_oplax_cat A C) (nerve_geometric_zero_cat C))
      (λ H, @oplax_precomp_func Terminal_cat A C H) _ _ (@native_terminal_source_functor_path A F))
    (@native_oplax_constant_precompose A C (fapp0 F Terminal_obj));

// The terminal branch is weakening; positive branches use the original left curry.
symbol native_geometric_peel (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (nerve_geometric_cube_cat C (succ n))
      (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n))
≔ @nat_elim
    (λ n : τ Nat_grpd, Functor (nerve_geometric_cube_cat C (succ n))
      (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n))
    (nerve_geometric_zero_encode (Functor_oplax_cat WalkingArrow_cat C))
    (λ n : τ Nat_grpd, λ _ : τ (Functor (nerve_geometric_cube_cat C (succ n))
      (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)),
      nerve_walking_left_curry_func (nerve_geometric_shape_cat (succ n)) C) n;

symbol native_geometric_step_factorization (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n)))
    (native_geometric_to_walking C (succ n))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func C n)
      (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking (Functor_oplax_cat WalkingArrow_cat C) n)
        (native_geometric_peel C n))))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n)))
      (native_geometric_to_walking C (succ n))
      (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func C n)
        (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking (Functor_oplax_cat WalkingArrow_cat C) n)
          (native_geometric_peel C n))))
    (@eq_sym _ _ _ (nerve_geometric_zero_decode_encode (Functor_oplax_cat WalkingArrow_cat C)))
    (λ n : τ Nat_grpd, λ _ : τ (@= (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n)))
      (native_geometric_to_walking C (succ n))
      (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func C n)
        (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking (Functor_oplax_cat WalkingArrow_cat C) n)
          (native_geometric_peel C n)))), @eq_refl _ _) n;

symbol GeometricPeelAxisLaw (C : Cat) (n : τ Nat_grpd) (a : τ (Obj WalkingArrow_cat)) : Grpd
≔ @= (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_geometric_cube_cat C n))
    (@comp_cat_fapp0 _ _ _
      (@nerve_oplax_postcomp_func (nerve_geometric_shape_cat n) (Functor_oplax_cat WalkingArrow_cat C) C
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C a))
      (native_geometric_peel C n))
    (@oplax_precomp_func (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat (succ n)) C
      (nerve_geometric_first_face_shape n a));

symbol native_geometric_peel_axis (C : Cat) (a : τ (Obj WalkingArrow_cat)) (n : τ Nat_grpd)
 : τ (GeometricPeelAxisLaw C n a)
≔ @nat_elim (λ n : τ Nat_grpd, GeometricPeelAxisLaw C n a)
    (@eq_trans _ _ _ _ (@native_geometric_zero_target (Functor_oplax_cat WalkingArrow_cat C) C
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C a))
      (@eq_sym _ _ _ (@native_oplax_constant_precompose WalkingArrow_cat C a)))
    (λ n : τ Nat_grpd, λ _ : τ (GeometricPeelAxisLaw C n a),
      @native_left_curry_first_axis WalkingArrow_cat (nerve_geometric_shape_cat (succ n)) C a) n;

symbol GeometricPeelKeepPath (C : Cat) (p n : τ Nat_grpd)
 (F : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))) : Grpd
≔ @= (Functor (nerve_geometric_cube_cat C (succ n))
      (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) p))
    (@comp_cat_fapp0 _ _ _ (native_geometric_peel C p)
      (@oplax_precomp_func (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n)) C
        (native_geometric_keep_map p n F)))
    (@comp_cat_fapp0 _ _ _
      (@oplax_precomp_func (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)
        (Functor_oplax_cat WalkingArrow_cat C) F)
      (native_geometric_peel C n));

symbol GeometricPeelKeepPositive (C : Cat) (n p : τ Nat_grpd) : Grpd
≔ @Pi_grpd (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
    (λ F, GeometricPeelKeepPath C p (succ n) F);

symbol native_geometric_peel_keep_positive (C : Cat) (n p : τ Nat_grpd)
 : τ (GeometricPeelKeepPositive C n p)
≔ @nat_elim (GeometricPeelKeepPositive C n)
    (λ F : τ (Functor Terminal_cat (nerve_geometric_shape_cat (succ n))),
      @eq_trans _ _ _ _
        (@eq_ap
          (Functor (nerve_geometric_cube_cat C (succ (succ n))) (Functor_oplax_cat WalkingArrow_cat C))
          (Functor (nerve_geometric_cube_cat C (succ (succ n)))
            (nerve_geometric_zero_cat (Functor_oplax_cat WalkingArrow_cat C)))
          (λ H, @comp_cat_fapp0 _ _ _ (nerve_geometric_zero_encode (Functor_oplax_cat WalkingArrow_cat C)) H)
          _ _ (@eq_sym _ _ _ (@nerve_left_curry_outer_face_path WalkingArrow_cat
            (nerve_geometric_shape_cat (succ n)) C (fapp0 F Terminal_obj))))
        (@eq_ap
          (Functor (Functor_oplax_cat (nerve_geometric_shape_cat (succ n)) (Functor_oplax_cat WalkingArrow_cat C))
            (nerve_geometric_zero_cat (Functor_oplax_cat WalkingArrow_cat C)))
          (Functor (nerve_geometric_cube_cat C (succ (succ n)))
            (nerve_geometric_zero_cat (Functor_oplax_cat WalkingArrow_cat C)))
          (λ H, @comp_cat_fapp0 _ _ _ H (native_geometric_peel C (succ n)))
          _ _ (@eq_sym _ _ _ (@native_oplax_terminal_precompose
            (nerve_geometric_shape_cat (succ n)) (Functor_oplax_cat WalkingArrow_cat C) F))))
    (λ p : τ Nat_grpd, λ _ : τ (GeometricPeelKeepPositive C n p),
      λ F : τ (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n))),
        @native_left_curry_source_path WalkingArrow_cat (nerve_geometric_shape_cat (succ p))
          (nerve_geometric_shape_cat (succ n)) C F) p;

symbol native_geometric_peel_keep (C : Cat) [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (GeometricPeelKeepPath C p n (@raw_left_geometric_face_shape p n f))
≔ @nat_elim
    (λ n : τ Nat_grpd, @Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
      @Pi_grpd (RawCubeFaceCode p n) (λ f : τ (RawCubeFaceCode p n),
        GeometricPeelKeepPath C p n (@raw_left_geometric_face_shape p n f))))
    (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
      @raw_cube_zero_elim p f
        (λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p zero),
          GeometricPeelKeepPath C p zero (@raw_left_geometric_face_shape p zero f)) (@eq_refl _ _))
    (λ n : τ Nat_grpd, λ _ : τ (@Pi_grpd Nat_grpd (λ p : τ Nat_grpd,
      @Pi_grpd (RawCubeFaceCode p n) (λ f : τ (RawCubeFaceCode p n),
        GeometricPeelKeepPath C p n (@raw_left_geometric_face_shape p n f)))),
      λ p : τ Nat_grpd, λ f : τ (RawCubeFaceCode p (succ n)),
        native_geometric_peel_keep_positive C n p (@raw_left_geometric_face_shape p (succ n) f)) n p f;
