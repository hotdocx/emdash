/*
  Native nerve construction and laws.
  Audited source: native_cube_face_evaluation.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_capability_comparison;
require open emdash.emdash3_2_native_cube_evaluation_views;
require open emdash.emdash3_2_native_generic_left_maps;

symbol nerve_walking_source_observation (C : Cat)
 : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat C) C)
    (@comp_cat_fapp0 _ _ _ (@cubical_src_func C) (nerve_walking_observe_func C))
    (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src))
≔ @eq_refl _ _;

symbol nerve_walking_target_observation (C : Cat)
 : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat C) C)
    (@comp_cat_fapp0 _ _ _ (@cubical_tgt_func C) (nerve_walking_observe_func C))
    (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt))
≔ @eq_refl _ _;

symbol nerve_oplax_eval_postcomp_path [I A B : Cat]
 (i : τ (Obj I)) (F : τ (Functor A B))
 : τ (@= (Functor (Functor_oplax_cat I A) B)
    (@comp_cat_fapp0 _ _ _ (@diagram_oplax_evaluation_at_func I B i)
      (@nerve_oplax_postcomp_func I A B F))
    (@comp_cat_fapp0 _ _ _ F (@diagram_oplax_evaluation_at_func I A i)))
≔ @eq_ap
    (Functor (Functor_cat (OddDual_cat I) (OddDual_cat A)) (OddDual_cat B))
    (Functor (Functor_oplax_cat I A) B)
    (λ H, @OddDual_func (Functor_cat (OddDual_cat I) (OddDual_cat A)) (OddDual_cat B) H)
    _ _ (@native_evaluation_postcompose_path (OddDual_cat I) (OddDual_cat A) (OddDual_cat B)
      i (@OddDual_func A B F));

symbol nerve_oplax_eval_precomp_path [I J C : Cat]
 (i : τ (Obj I)) (F : τ (Functor I J))
 : τ (@= (Functor (Functor_oplax_cat J C) C)
    (@comp_cat_fapp0 _ _ _ (@diagram_oplax_evaluation_at_func I C i)
      (@oplax_precomp_func I J C F))
    (@diagram_oplax_evaluation_at_func J C (fapp0 F i)))
≔ @eq_ap
    (Functor (Functor_cat (OddDual_cat J) (OddDual_cat C)) (OddDual_cat C))
    (Functor (Functor_oplax_cat J C) C)
    (λ H, @OddDual_func (Functor_cat (OddDual_cat J) (OddDual_cat C)) (OddDual_cat C) H)
    _ _ (@native_evaluation_precompose_path (OddDual_cat I) (OddDual_cat J) (OddDual_cat C)
      i (@OddDual_func I J F));

// Whole fixed-argument projection of the existing lax composition owner.
symbol native_lax_postcomposition_at_path [I A B : Cat] (D : τ (Functor I A))
 : τ (@= (Functor (Functor_cat A B) (Functor_cat I B))
    (@comp_cat_fapp0 _ _ _ (@fapp0_func (Functor_cat I A) (Functor_cat I B) D)
      (nerve_lax_postcomposition_func I A B))
    (@comp_cat_con_func I A B D))
≔ @eq_refl _ _;

symbol nerve_oplax_postcomposition_at_path [I A B : Cat]
 (D : τ (Functor I A))
 : τ (@= (Functor (Functor_oplax_cat A B) (Functor_oplax_cat I B))
    (@comp_cat_fapp0 _ _ _
      (@diagram_oplax_evaluation_at_func (Functor_oplax_cat I A)
        (Functor_oplax_cat I B) (@OddDual_func I A D))
      (nerve_oplax_postcomposition_func I A B))
    (@oplax_precomp_func I A B D))
≔ @eq_ap
    (Functor (Functor_cat (OddDual_cat A) (OddDual_cat B))
      (Functor_cat (OddDual_cat I) (OddDual_cat B)))
    (Functor (Functor_oplax_cat A B) (Functor_oplax_cat I B))
    (λ H, @OddDual_func (Functor_cat (OddDual_cat A) (OddDual_cat B))
      (Functor_cat (OddDual_cat I) (OddDual_cat B)) H)
    _ _ (@native_lax_postcomposition_at_path (OddDual_cat I) (OddDual_cat A) (OddDual_cat B)
      (@OddDual_func I A D));

symbol nerve_left_curry_outer_face_path [I B C : Cat] (b : τ (Obj B))
 : τ (@= (Functor (Functor_oplax_cat (GrayTensor_R I B) C) (Functor_oplax_cat I C))
    (@comp_cat_fapp0 _ _ _
      (@diagram_oplax_evaluation_at_func B (Functor_oplax_cat I C) b)
      (nerve_left_curry_func I B C))
    (@oplax_precomp_func I (GrayTensor_R I B) C (@nerve_left_coordinate_diagram I B b)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_oplax_cat (Functor_oplax_cat I (GrayTensor_R I B))
        (Functor_oplax_cat I C)) (Functor_oplax_cat I C))
      (Functor (Functor_oplax_cat (GrayTensor_R I B) C) (Functor_oplax_cat I C))
      (λ H, @comp_cat_fapp0 _ _ _ H (nerve_oplax_postcomposition_func I (GrayTensor_R I B) C))
      _ _ (@nerve_oplax_eval_precomp_path B (Functor_oplax_cat I (GrayTensor_R I B))
        (Functor_oplax_cat I C) b (nerve_left_coevaluation_func I B)))
    (@nerve_oplax_postcomposition_at_path I (GrayTensor_R I B) C
      (@nerve_left_coordinate_diagram I B b));
