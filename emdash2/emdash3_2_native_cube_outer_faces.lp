/*
  Native nerve construction and laws.
  Audited source: native_cube_outer_faces.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_face_evaluation;
require open emdash.emdash3_2_native_cube_reconstruction;

symbol native_walking_cube_source_decode_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C n))
    (@comp_cat_fapp0 _ _ _ (@cubical_src_func (CubicalLevel_cat C n))
      (nerve_walking_cube_decode C (succ n)))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C n)
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat C n) walking_arrow_src)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_oplax_cat WalkingArrow_cat (CubicalLevel_cat C n)) (CubicalLevel_cat C n))
      (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C n))
      (λ H, @comp_cat_fapp0 _ _ _ H
        (@nerve_oplax_postcomp_func WalkingArrow_cat (nerve_walking_cube_cat C n)
          (CubicalLevel_cat C n) (nerve_walking_cube_decode C n)))
      _ _ (nerve_walking_source_observation (CubicalLevel_cat C n)))
    (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat C n)
      (CubicalLevel_cat C n) walking_arrow_src (nerve_walking_cube_decode C n));

symbol native_walking_cube_target_decode_path (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C n))
    (@comp_cat_fapp0 _ _ _ (@cubical_tgt_func (CubicalLevel_cat C n))
      (nerve_walking_cube_decode C (succ n)))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C n)
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat (nerve_walking_cube_cat C n) walking_arrow_tgt)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_oplax_cat WalkingArrow_cat (CubicalLevel_cat C n)) (CubicalLevel_cat C n))
      (Functor (nerve_walking_cube_cat C (succ n)) (CubicalLevel_cat C n))
      (λ H, @comp_cat_fapp0 _ _ _ H
        (@nerve_oplax_postcomp_func WalkingArrow_cat (nerve_walking_cube_cat C n)
          (CubicalLevel_cat C n) (nerve_walking_cube_decode C n)))
      _ _ (nerve_walking_target_observation (CubicalLevel_cat C n)))
    (@nerve_oplax_eval_postcomp_path WalkingArrow_cat (nerve_walking_cube_cat C n)
      (CubicalLevel_cat C n) walking_arrow_tgt (nerve_walking_cube_decode C n));
