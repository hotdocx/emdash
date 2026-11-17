/*
  Native nerve construction and laws.
  Audited source: native_geometric_target_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_left_curry_parameter_paths;
require open emdash.emdash3_2_native_geometric_walking_factorization;

symbol WalkingShiftTargetLaw [C D : Cat] (F : τ (Functor C D)) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)
                  (nerve_walking_cube_cat D (succ n)))
    (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map C D F (succ n)) (nerve_walking_shift_func C n))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func D n)
      (@native_walking_iterate_map (Functor_oplax_cat WalkingArrow_cat C) (Functor_oplax_cat WalkingArrow_cat D)
        (@nerve_oplax_postcomp_func WalkingArrow_cat C D F) n));

symbol native_walking_shift_target_path [C D : Cat] (F : τ (Functor C D)) (n : τ Nat_grpd)
 : τ (@WalkingShiftTargetLaw C D F n)
≔ @nat_elim (λ n : τ Nat_grpd, @WalkingShiftTargetLaw C D F n)
    (@eq_refl _ _)
    (λ n : τ Nat_grpd, λ p : τ (@WalkingShiftTargetLaw C D F n),
      @native_walking_postcomp_square
        (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)
        (nerve_walking_cube_cat C (succ n))
        (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat D) n)
        (nerve_walking_cube_cat D (succ n))
        (nerve_walking_shift_func C n) (@native_walking_iterate_map C D F (succ n))
        (@native_walking_iterate_map (Functor_oplax_cat WalkingArrow_cat C) (Functor_oplax_cat WalkingArrow_cat D)
          (@nerve_oplax_postcomp_func WalkingArrow_cat C D F) n)
        (nerve_walking_shift_func D n) p) n;

symbol GeometricPositiveTargetPath (n : τ Nat_grpd) (C D : Cat) (F : τ (Functor C D)) : Grpd
≔ @= (Functor (Functor_oplax_cat (GrayCubePos_R n) C) (nerve_walking_cube_cat D (succ n)))
    (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map C D F (succ n))
      (nerve_geometric_positive_to_walking n C))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_positive_to_walking n D)
      (@nerve_oplax_postcomp_func (GrayCubePos_R n) C D F));

symbol GeometricPositiveTargetLaw (n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (Obj Cat_cat) (λ C : Cat,
    @Pi_grpd (Obj Cat_cat) (λ D : Cat,
      @Pi_grpd (Functor C D) (λ F, GeometricPositiveTargetPath n C D F)));

symbol native_geometric_positive_target_path (n : τ Nat_grpd) : τ (GeometricPositiveTargetLaw n)
≔ @nat_elim GeometricPositiveTargetLaw
    (λ (C D : Cat), λ F : τ (Functor C D), @eq_refl _ _)
    (λ n : τ Nat_grpd, λ ih : τ (GeometricPositiveTargetLaw n),
      λ (C D : Cat), λ F : τ (Functor C D),
        @eq_trans _ _ _ _
          (@eq_ap
            (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ n))
              (nerve_walking_cube_cat D (succ (succ n))))
            (Functor (Functor_oplax_cat (GrayCubePos_R (succ n)) C) (nerve_walking_cube_cat D (succ (succ n))))
            (λ K, @comp_cat_fapp0 _ _ _ K
              (@comp_cat_fapp0 _ _ _
                (nerve_geometric_positive_to_walking n (Functor_oplax_cat WalkingArrow_cat C))
                (nerve_walking_left_curry_func (GrayCubePos_R n) C)))
            _ _ (@native_walking_shift_target_path C D F (succ n)))
          (@eq_trans _ _ _ _
            (@eq_ap
              (Functor (Functor_oplax_cat (GrayCubePos_R n) (Functor_oplax_cat WalkingArrow_cat C))
                (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat D) (succ n)))
              (Functor (Functor_oplax_cat (GrayCubePos_R (succ n)) C) (nerve_walking_cube_cat D (succ (succ n))))
              (λ K, @comp_cat_fapp0 _ _ _ (nerve_walking_shift_func D (succ n))
                (@comp_cat_fapp0 _ _ _ K (nerve_walking_left_curry_func (GrayCubePos_R n) C)))
              _ _ (ih (Functor_oplax_cat WalkingArrow_cat C) (Functor_oplax_cat WalkingArrow_cat D)
                (@nerve_oplax_postcomp_func WalkingArrow_cat C D F)))
            (@eq_ap
              (Functor (Functor_oplax_cat (GrayCubePos_R (succ n)) C)
                (Functor_oplax_cat (GrayCubePos_R n) (Functor_oplax_cat WalkingArrow_cat D)))
              (Functor (Functor_oplax_cat (GrayCubePos_R (succ n)) C) (nerve_walking_cube_cat D (succ (succ n))))
              (λ K, @comp_cat_fapp0 _ _ _ (nerve_walking_shift_func D (succ n))
                (@comp_cat_fapp0 _ _ _ (nerve_geometric_positive_to_walking n (Functor_oplax_cat WalkingArrow_cat D)) K))
              _ _ (@native_left_curry_target_path WalkingArrow_cat (GrayCubePos_R n) C D F)))) n;

symbol GeometricTargetLaw (n : τ Nat_grpd) (C D : Cat) (F : τ (Functor C D)) : Grpd
≔ @= (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat D n))
    (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map C D F n) (native_geometric_to_walking C n))
    (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking D n)
      (@nerve_oplax_postcomp_func (nerve_geometric_shape_cat n) C D F));

symbol native_geometric_target_path [C D : Cat] (F : τ (Functor C D)) (n : τ Nat_grpd)
 : τ (GeometricTargetLaw n C D F)
≔ @nat_elim (λ n : τ Nat_grpd, GeometricTargetLaw n C D F)
    (@eq_sym _ _ _ (@nerve_oplax_eval_postcomp_path Terminal_cat C D Terminal_obj F))
    (λ n : τ Nat_grpd, λ _ : τ (GeometricTargetLaw n C D F),
      native_geometric_positive_target_path n C D F) n;
