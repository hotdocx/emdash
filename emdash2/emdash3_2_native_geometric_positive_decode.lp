/*
  Native nerve construction and laws.
  Audited source: native_geometric_positive_decode.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_postcomposition_consumers;
require open emdash.emdash3_2_native_walking_shift;
require open emdash.emdash3_2_gray_cubes;

symbol nerve_geometric_positive_to_walking (n : τ Nat_grpd)
  : τ (@Pi_grpd (Obj Cat_cat)
      (λ C : Cat, Functor (Functor_oplax_cat (@GrayCubePos_R n) C)
        (@nerve_walking_cube_cat C (succ n))))
≔ @nat_elim
    (λ k : τ Nat_grpd, @Pi_grpd (Obj Cat_cat)
      (λ C : Cat, Functor (Functor_oplax_cat (@GrayCubePos_R k) C)
        (@nerve_walking_cube_cat C (succ k))))
    (λ C : Cat, @id_func (Functor_oplax_cat WalkingArrow_cat C))
    (λ k : τ Nat_grpd,
      λ R : τ (@Pi_grpd (Obj Cat_cat)
        (λ C : Cat, Functor (Functor_oplax_cat (@GrayCubePos_R k) C)
          (@nerve_walking_cube_cat C (succ k)))),
      λ C : Cat,
        @comp_cat_fapp0
          (Functor_oplax_cat (@GrayCubePos_R (succ k)) C)
          (@nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ k))
          (@nerve_walking_cube_cat C (succ (succ k)))
          (nerve_walking_shift_func C (succ k))
          (@comp_cat_fapp0
            (Functor_oplax_cat (@GrayCubePos_R (succ k)) C)
            (Functor_oplax_cat (@GrayCubePos_R k) (Functor_oplax_cat WalkingArrow_cat C))
            (@nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ k))
            (R (Functor_oplax_cat WalkingArrow_cat C))
            (nerve_walking_left_curry_func (@GrayCubePos_R k) C))) n;

symbol nerve_geometric_positive_decode (C : Cat) (n : τ Nat_grpd)
  : τ (Functor (Functor_oplax_cat (@GrayCubePos_R n) C) (@CubicalLevel_cat C (succ n)))
≔ @comp_cat_fapp0 _ _ _ (@nerve_walking_cube_decode C (succ n))
    (nerve_geometric_positive_to_walking n C);
