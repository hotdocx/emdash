/*
  Native nerve construction and laws.
  Audited source: native_walking_cube_maps.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_curried_square_maps;

symbol nerve_walking_cube_cat (C : Cat) (n : τ Nat_grpd) : Cat
≔ @nat_elim (λ _ : τ Nat_grpd, Obj Cat_cat) C
    (λ _ : τ Nat_grpd, λ D : Cat, Functor_oplax_cat WalkingArrow_cat D) n;

symbol nerve_walking_cube_decode (C : Cat) (n : τ Nat_grpd)
  : τ (Functor (@nerve_walking_cube_cat C n) (@CubicalLevel_cat C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (@nerve_walking_cube_cat C k) (@CubicalLevel_cat C k))
    (@id_func C)
    (λ k : τ Nat_grpd,
      λ D : τ (Functor (@nerve_walking_cube_cat C k) (@CubicalLevel_cat C k)),
        @comp_cat_fapp0
          (Functor_oplax_cat WalkingArrow_cat (@nerve_walking_cube_cat C k))
          (Functor_oplax_cat WalkingArrow_cat (@CubicalLevel_cat C k))
          (@LaxArrow_cat (@CubicalLevel_cat C k))
          (nerve_walking_observe_func (@CubicalLevel_cat C k))
          (@nerve_oplax_postcomp_func WalkingArrow_cat
            (@nerve_walking_cube_cat C k) (@CubicalLevel_cat C k) D)) n;

symbol nerve_walking_cube_encode (C : Cat) (n : τ Nat_grpd)
  : τ (Functor (@CubicalLevel_cat C n) (@nerve_walking_cube_cat C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (@CubicalLevel_cat C k) (@nerve_walking_cube_cat C k))
    (@id_func C)
    (λ k : τ Nat_grpd,
      λ E : τ (Functor (@CubicalLevel_cat C k) (@nerve_walking_cube_cat C k)),
        @comp_cat_fapp0
          (@LaxArrow_cat (@CubicalLevel_cat C k))
          (Functor_oplax_cat WalkingArrow_cat (@CubicalLevel_cat C k))
          (Functor_oplax_cat WalkingArrow_cat (@nerve_walking_cube_cat C k))
          (@nerve_oplax_postcomp_func WalkingArrow_cat
            (@CubicalLevel_cat C k) (@nerve_walking_cube_cat C k) E)
          (nerve_walking_realize_func (@CubicalLevel_cat C k))) n;
