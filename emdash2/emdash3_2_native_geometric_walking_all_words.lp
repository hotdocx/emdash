/*
  Native nerve construction and laws.
  Audited source: native_geometric_walking_all_words.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_peeling;

symbol PhysicalGeometricWalkingLaw (C : Cat) (p n : τ Nat_grpd)
 (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C p))
    (@comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p n (@raw_cube_reverse p n f))
      (native_geometric_to_walking C n))
    (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking C p)
      (@oplax_precomp_func (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n) C
        (@raw_left_geometric_face_shape p n f)));

symbol PhysicalGeometricWalkingMotive (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @Pi_grpd (Obj Cat_cat) (λ C : Cat, PhysicalGeometricWalkingLaw C p n f);

symbol native_physical_geometric_walking_path [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (PhysicalGeometricWalkingMotive p n f)
≔ @ind_RawCubeFaceCodeData PhysicalGeometricWalkingMotive
    (λ C : Cat, @eq_refl _ _)

    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (PhysicalGeometricWalkingMotive p n f), λ C : Cat,
      (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n))) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _
    (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_left p n (@raw_cube_reverse p n f))) K)) _ _
    (native_geometric_step_factorization C n))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C
    p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _
    _ K (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking (Functor_oplax_cat WalkingArrow_cat C) n)
    (native_geometric_peel C n)))) _ _ (@native_walking_append_left_path C p n (@raw_cube_reverse p n f)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat
    (Functor_oplax_cat WalkingArrow_cat C) p)) (Functor (nerve_geometric_cube_cat C (succ n))
    (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map (Functor_oplax_cat
    WalkingArrow_cat C) C (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src) p)
    (@comp_cat_fapp0 _ _ _ K (native_geometric_peel C n)))) _ _ (ih (Functor_oplax_cat WalkingArrow_cat C)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) p) (nerve_walking_cube_cat C
    p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _
    _ K (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)
    (Functor_oplax_cat WalkingArrow_cat C) (@raw_left_geometric_face_shape p n f)) (native_geometric_peel C
    n)))) _ _ (@native_geometric_target_path (Functor_oplax_cat WalkingArrow_cat C) C
    (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src) p))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_geometric_cube_cat
    C p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _
    _ _ (native_geometric_to_walking C p) (@comp_cat_fapp0 _ _ _ K (native_geometric_peel C n)))) _ _
    (@native_oplax_fixed_prepost (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n) (Functor_oplax_cat
    WalkingArrow_cat C) C (@raw_left_geometric_face_shape p n f) (@diagram_oplax_evaluation_at_func
    WalkingArrow_cat C walking_arrow_src)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_geometric_cube_cat C n)) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _
    (native_geometric_to_walking C p) (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func (nerve_geometric_shape_cat p)
    (nerve_geometric_shape_cat n) C (@raw_left_geometric_face_shape p n f)) K))) _ _ (native_geometric_peel_axis
    C walking_arrow_src n))
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_geometric_cube_cat C p)) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _
    (native_geometric_to_walking C p) K)) _ _ (@nerve_oplax_precomp_comp_path (nerve_geometric_shape_cat p)
    (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat (succ n)) C (@raw_left_geometric_face_shape p n f)
    (nerve_geometric_first_face_shape n walking_arrow_src))))))))))

    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (PhysicalGeometricWalkingMotive p n f), λ C : Cat,
      (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n))) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _
    (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_right p n (@raw_cube_reverse p n f))) K)) _ _
    (native_geometric_step_factorization C n))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C
    p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _
    _ K (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking (Functor_oplax_cat WalkingArrow_cat C) n)
    (native_geometric_peel C n)))) _ _ (@native_walking_append_right_path C p n (@raw_cube_reverse p n f)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat
    (Functor_oplax_cat WalkingArrow_cat C) p)) (Functor (nerve_geometric_cube_cat C (succ n))
    (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map (Functor_oplax_cat
    WalkingArrow_cat C) C (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt) p)
    (@comp_cat_fapp0 _ _ _ K (native_geometric_peel C n)))) _ _ (ih (Functor_oplax_cat WalkingArrow_cat C)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) p) (nerve_walking_cube_cat C
    p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _
    _ K (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)
    (Functor_oplax_cat WalkingArrow_cat C) (@raw_left_geometric_face_shape p n f)) (native_geometric_peel C
    n)))) _ _ (@native_geometric_target_path (Functor_oplax_cat WalkingArrow_cat C) C
    (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt) p))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_geometric_cube_cat
    C p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _
    _ _ (native_geometric_to_walking C p) (@comp_cat_fapp0 _ _ _ K (native_geometric_peel C n)))) _ _
    (@native_oplax_fixed_prepost (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n) (Functor_oplax_cat
    WalkingArrow_cat C) C (@raw_left_geometric_face_shape p n f) (@diagram_oplax_evaluation_at_func
    WalkingArrow_cat C walking_arrow_tgt)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_geometric_cube_cat C n)) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _
    (native_geometric_to_walking C p) (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func (nerve_geometric_shape_cat p)
    (nerve_geometric_shape_cat n) C (@raw_left_geometric_face_shape p n f)) K))) _ _ (native_geometric_peel_axis
    C walking_arrow_tgt n))
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_geometric_cube_cat C p)) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C p)) (λ K, (@comp_cat_fapp0 _ _ _
    (native_geometric_to_walking C p) K)) _ _ (@nerve_oplax_precomp_comp_path (nerve_geometric_shape_cat p)
    (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat (succ n)) C (@raw_left_geometric_face_shape p n f)
    (nerve_geometric_first_face_shape n walking_arrow_tgt))))))))))

    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (PhysicalGeometricWalkingMotive p n f), λ C : Cat,
      (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n))) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ p))) (λ K, (@comp_cat_fapp0 _ _ _
    (@raw_walking_cube_face_func C (succ p) (succ n) (@raw_cube_append_keep p n (@raw_cube_reverse p n f))) K))
    _ _ (native_geometric_step_factorization C n))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C
    (succ p))) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ p))) (λ K,
    (@comp_cat_fapp0 _ _ _ K (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking (Functor_oplax_cat
    WalkingArrow_cat C) n) (native_geometric_peel C n)))) _ _ (@native_walking_append_keep_path C p n
    (@raw_cube_reverse p n f)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat
    (Functor_oplax_cat WalkingArrow_cat C) p)) (Functor (nerve_geometric_cube_cat C (succ n))
    (nerve_walking_cube_cat C (succ p))) (λ K, (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func C p)
    (@comp_cat_fapp0 _ _ _ K (native_geometric_peel C n)))) _ _ (ih (Functor_oplax_cat WalkingArrow_cat C)))
  (@eq_trans _ _ _ _
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_geometric_cube_cat (Functor_oplax_cat
    WalkingArrow_cat C) p)) (Functor (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ p)))
    (λ K, (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func C p) (@comp_cat_fapp0 _ _ _
    (native_geometric_to_walking (Functor_oplax_cat WalkingArrow_cat C) p) K))) _ _ (@eq_sym _ _ _
    (@native_geometric_peel_keep C p n f)))
  (@eq_ap (Functor (nerve_geometric_cube_cat C (succ p)) (nerve_walking_cube_cat C (succ p))) (Functor
    (nerve_geometric_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ p))) (λ K, (@comp_cat_fapp0 _ _ _ K
    (@oplax_precomp_func (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n)) C
    (native_geometric_keep_map p n (@raw_left_geometric_face_shape p n f))))) _ _ (@eq_sym _ _ _
    (native_geometric_step_factorization C p)))))))) p n f;

// Return to the existing native/rightmost coordinate convention by involution.
symbol native_geometric_walking_face_path [C : Cat] [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (GeometricWalkingFaceLaw C p n f)
≔ @eq_trans _ _ _ _
    (@eq_ap (RawCubeFaceCode p n)
      (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C p))
      (λ g, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p n g) (native_geometric_to_walking C n))
      _ _ (@eq_sym _ _ _ (@raw_cube_reverse_involution p n (@cube_face_code_raw p n f))))
    (@native_physical_geometric_walking_path p n (@raw_cube_reverse p n (@cube_face_code_raw p n f)) C);

symbol native_geometric_face_decode_path [C : Cat] [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
    (@comp_cat_fapp0 _ _ _ (@cube_face_action_func C p n f) (nerve_geometric_cube_decode C n))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_cube_decode C p) (@geometric_cube_face_func C p n f)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n))
      (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
      (λ K, @comp_cat_fapp0 _ _ _ (@cube_face_action_func C p n f) K)
      _ _ (native_geometric_decode_factorization C n))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor (nerve_walking_cube_cat C n) (CubicalLevel_cat C p))
        (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
        (λ K, @comp_cat_fapp0 _ _ _ K (native_geometric_to_walking C n))
        _ _ (@walking_cube_face_decode_path C p n f))
      (@eq_trans _ _ _ _
        (@eq_ap (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C p))
          (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
          (λ K, @comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C p) K)
          _ _ (@native_geometric_walking_face_path C p n f))
        (@eq_ap (Functor (nerve_geometric_cube_cat C p) (CubicalLevel_cat C p))
          (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C p))
          (λ K, @comp_cat_fapp0 _ _ _ K (@geometric_cube_face_func C p n f))
          _ _ (@eq_sym _ _ _ (native_geometric_decode_factorization C p)))));

// The reverse square uses the original retained inverse maps.
symbol native_geometric_face_encode_path [C : Cat] [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (CubicalLevel_cat C n) (nerve_geometric_cube_cat C p))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_cube_encode C p) (@cube_face_action_func C p n f))
    (@comp_cat_fapp0 _ _ _ (@geometric_cube_face_func C p n f) (nerve_geometric_cube_encode C n)))
≔ @omega_equiv_inverse_square_path Cat_cat
    (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n)
    (nerve_geometric_cube_cat C p) (CubicalLevel_cat C p)
    (@geometric_cube_face_func C p n f) (@cube_face_action_func C p n f)
    (nerve_geometric_cube_decode C n) (nerve_geometric_cube_decode C p)
    (nerve_geometric_cube_omega_along C n) (nerve_geometric_cube_omega_along C p)
    (@eq_sym _ _ _ (@native_geometric_face_decode_path C p n f));
