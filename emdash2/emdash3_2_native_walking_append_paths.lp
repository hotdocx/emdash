/*
  Native nerve construction and laws.
  Audited source: native_walking_append_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_left_coevaluation_naturality;

// Actual iteration of fixed oplax postcomposition; no coefficient cast.
symbol native_walking_iterate_map [A B : Cat] (F : τ (Functor A B)) (n : τ Nat_grpd)
 : τ (Functor (nerve_walking_cube_cat A n) (nerve_walking_cube_cat B n))
≔ @nat_elim (λ n : τ Nat_grpd, Functor (nerve_walking_cube_cat A n) (nerve_walking_cube_cat B n))
    F
    (λ n : τ Nat_grpd,
      λ previous : τ (Functor (nerve_walking_cube_cat A n) (nerve_walking_cube_cat B n)),
      @nerve_oplax_postcomp_func WalkingArrow_cat (nerve_walking_cube_cat A n) (nerve_walking_cube_cat B n) previous) n;

// Proof-only lifting of a whole square through the existing fixed Hom action.
symbol native_walking_postcomp_square [X Y Z W : Cat]
 (F : τ (Functor X Y)) (H : τ (Functor Y W))
 (G : τ (Functor X Z)) (K : τ (Functor Z W))
 (p : τ (@= (Functor X W) (@comp_cat_fapp0 _ _ _ H F) (@comp_cat_fapp0 _ _ _ K G)))
 : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat X) (Functor_oplax_cat WalkingArrow_cat W))
    (@comp_cat_fapp0 _ _ _ (@nerve_oplax_postcomp_func WalkingArrow_cat Y W H)
      (@nerve_oplax_postcomp_func WalkingArrow_cat X Y F))
    (@comp_cat_fapp0 _ _ _ (@nerve_oplax_postcomp_func WalkingArrow_cat Z W K)
      (@nerve_oplax_postcomp_func WalkingArrow_cat X Z G)))
≔ @eq_trans _ _ _ _ (@nerve_oplax_postcomp_comp_path WalkingArrow_cat X Y W F H)
    (@eq_trans _ _ _ _
      (@eq_ap (Functor X W)
        (Functor (Functor_oplax_cat WalkingArrow_cat X) (Functor_oplax_cat WalkingArrow_cat W))
        (λ J, @nerve_oplax_postcomp_func WalkingArrow_cat X W J) _ _ p)
      (@eq_sym _ _ _ (@nerve_oplax_postcomp_comp_path WalkingArrow_cat X Z W G K)));

symbol WalkingAppendLaw_left (C : Cat) (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C p))
    (@comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_left p n f))
      (nerve_walking_shift_func C n))
    (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map (Functor_oplax_cat WalkingArrow_cat C) C (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src) p)
      (@raw_walking_cube_face_func (Functor_oplax_cat WalkingArrow_cat C) p n f));

symbol native_walking_append_left_path [C : Cat] [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (WalkingAppendLaw_left C p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), WalkingAppendLaw_left C p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_left C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ n)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_left p n f)) H)
            _ _ (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n))
              walking_arrow_src (nerve_walking_shift_func C n)))
          (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C p))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) walking_arrow_src)) _ _ ih))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_left C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ n)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_left p n f)) H)
            _ _ (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n))
              walking_arrow_tgt (nerve_walking_shift_func C n)))
          (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C p))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) walking_arrow_tgt)) _ _ ih))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_left C p n f),
        @native_walking_postcomp_square (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n)) (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) p) (nerve_walking_cube_cat C p)
          (nerve_walking_shift_func C n)
          (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_left p n f))
          (@raw_walking_cube_face_func (Functor_oplax_cat WalkingArrow_cat C) p n f)
          (@native_walking_iterate_map (Functor_oplax_cat WalkingArrow_cat C) C (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src) p) ih) p n f;

symbol WalkingAppendLaw_right (C : Cat) (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C p))
    (@comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_right p n f))
      (nerve_walking_shift_func C n))
    (@comp_cat_fapp0 _ _ _ (@native_walking_iterate_map (Functor_oplax_cat WalkingArrow_cat C) C (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt) p)
      (@raw_walking_cube_face_func (Functor_oplax_cat WalkingArrow_cat C) p n f));

symbol native_walking_append_right_path [C : Cat] [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (WalkingAppendLaw_right C p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), WalkingAppendLaw_right C p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_right C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ n)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_right p n f)) H)
            _ _ (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n))
              walking_arrow_src (nerve_walking_shift_func C n)))
          (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C p))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) walking_arrow_src)) _ _ ih))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_right C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ n)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_right p n f)) H)
            _ _ (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n))
              walking_arrow_tgt (nerve_walking_shift_func C n)))
          (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C p))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C p))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) walking_arrow_tgt)) _ _ ih))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_right C p n f),
        @native_walking_postcomp_square (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n)) (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) p) (nerve_walking_cube_cat C p)
          (nerve_walking_shift_func C n)
          (@raw_walking_cube_face_func C p (succ n) (@raw_cube_append_right p n f))
          (@raw_walking_cube_face_func (Functor_oplax_cat WalkingArrow_cat C) p n f)
          (@native_walking_iterate_map (Functor_oplax_cat WalkingArrow_cat C) C (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt) p) ih) p n f;

symbol WalkingAppendLaw_keep (C : Cat) (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ p)))
    (@comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C (succ p) (succ n) (@raw_cube_append_keep p n f))
      (nerve_walking_shift_func C n))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_shift_func C p)
      (@raw_walking_cube_face_func (Functor_oplax_cat WalkingArrow_cat C) p n f));

symbol native_walking_append_keep_path [C : Cat] [p n : τ Nat_grpd] (f : τ (RawCubeFaceCode p n))
 : τ (WalkingAppendLaw_keep C p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), WalkingAppendLaw_keep C p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_keep C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ n)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ p)))
            (λ H, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C (succ p) (succ n) (@raw_cube_append_keep p n f)) H)
            _ _ (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n))
              walking_arrow_src (nerve_walking_shift_func C n)))
          (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ p)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ p)))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) walking_arrow_src)) _ _ ih))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_keep C p n f),
        @eq_trans _ _ _ _
          (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ n)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ p)))
            (λ H, @comp_cat_fapp0 _ _ _ (@raw_walking_cube_face_func C (succ p) (succ n) (@raw_cube_append_keep p n f)) H)
            _ _ (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n))
              walking_arrow_tgt (nerve_walking_shift_func C n)))
          (@eq_ap (Functor (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ p)))
            (Functor (Functor_oplax_cat WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)) (nerve_walking_cube_cat C (succ p)))
            (λ H, @comp_cat_fapp0 _ _ _ H
              (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) walking_arrow_tgt)) _ _ ih))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ ih : τ (WalkingAppendLaw_keep C p n f),
        @native_walking_postcomp_square (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n) (nerve_walking_cube_cat C (succ n)) (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) p) (nerve_walking_cube_cat C (succ p))
          (nerve_walking_shift_func C n)
          (@raw_walking_cube_face_func C (succ p) (succ n) (@raw_cube_append_keep p n f))
          (@raw_walking_cube_face_func (Functor_oplax_cat WalkingArrow_cat C) p n f)
          (nerve_walking_shift_func C p) ih) p n f;
