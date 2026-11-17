/*
  Native nerve construction and laws.
  Audited source: native_cube_reconstruction.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_retraction;
require open emdash.emdash3_2_native_nerve_composite_review;
require open emdash.emdash3_2_iso_evidence_constructors;

symbol nerve_walking_reconstruction_lift [A B : Cat]
  (D : τ (Functor A B)) (E : τ (Functor B A))
  (p : τ (@= (Functor B B) (@comp_cat_fapp0 B A B D E) (@id_func B)))
  : τ (@= (Functor (@LaxArrow_cat B) (@LaxArrow_cat B))
      (@comp_cat_fapp0 (@LaxArrow_cat B) (Functor_oplax_cat WalkingArrow_cat A)
        (@LaxArrow_cat B)
        (@comp_cat_fapp0 (Functor_oplax_cat WalkingArrow_cat A)
          (Functor_oplax_cat WalkingArrow_cat B) (@LaxArrow_cat B)
          (nerve_walking_observe_func B) (@nerve_oplax_postcomp_func WalkingArrow_cat A B D))
        (@comp_cat_fapp0 (@LaxArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B)
          (Functor_oplax_cat WalkingArrow_cat A)
          (@nerve_oplax_postcomp_func WalkingArrow_cat B A E) (nerve_walking_realize_func B)))
      (@id_func (@LaxArrow_cat B)))
≔ @eq_trans (Functor (@LaxArrow_cat B) (@LaxArrow_cat B)) _ _ _
    (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B))
      (Functor (@LaxArrow_cat B) (@LaxArrow_cat B))
      (λ H : τ (Functor (Functor_oplax_cat WalkingArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B)),
        @comp_cat_fapp0 (@LaxArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B) (@LaxArrow_cat B)
          (nerve_walking_observe_func B)
          (@comp_cat_fapp0 (@LaxArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B)
            (Functor_oplax_cat WalkingArrow_cat B) H (nerve_walking_realize_func B)))
      _ _ (@nerve_oplax_postcomp_comp_path WalkingArrow_cat B A B E D))
    (@eq_trans (Functor (@LaxArrow_cat B) (@LaxArrow_cat B)) _ _ _
      (@eq_ap (Functor B B) (Functor (@LaxArrow_cat B) (@LaxArrow_cat B))
        (λ H : τ (Functor B B),
          @comp_cat_fapp0 (@LaxArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B) (@LaxArrow_cat B)
            (nerve_walking_observe_func B)
            (@comp_cat_fapp0 (@LaxArrow_cat B) (Functor_oplax_cat WalkingArrow_cat B)
              (Functor_oplax_cat WalkingArrow_cat B)
              (@nerve_oplax_postcomp_func WalkingArrow_cat B B H) (nerve_walking_realize_func B)))
        _ _ p)
      (nerve_walking_observe_realize_path B));

symbol nerve_walking_cube_reconstruction (C : Cat) (n : τ Nat_grpd)
  : τ (@= (Functor (@CubicalLevel_cat C n) (@CubicalLevel_cat C n))
      (@comp_cat_fapp0 (@CubicalLevel_cat C n) (@nerve_walking_cube_cat C n)
        (@CubicalLevel_cat C n)
        (@nerve_walking_cube_decode C n) (@nerve_walking_cube_encode C n))
      (@id_func (@CubicalLevel_cat C n)))
≔ @nat_elim
    (λ k : τ Nat_grpd,
      @= (Functor (@CubicalLevel_cat C k) (@CubicalLevel_cat C k))
        (@comp_cat_fapp0 (@CubicalLevel_cat C k) (@nerve_walking_cube_cat C k)
          (@CubicalLevel_cat C k)
          (@nerve_walking_cube_decode C k) (@nerve_walking_cube_encode C k))
        (@id_func (@CubicalLevel_cat C k)))
    (@eq_refl (Functor C C) (@id_func C))
    (λ k : τ Nat_grpd,
      λ p : τ (@= (Functor (@CubicalLevel_cat C k) (@CubicalLevel_cat C k))
        (@comp_cat_fapp0 (@CubicalLevel_cat C k) (@nerve_walking_cube_cat C k)
          (@CubicalLevel_cat C k)
          (@nerve_walking_cube_decode C k) (@nerve_walking_cube_encode C k))
        (@id_func (@CubicalLevel_cat C k))),
      @nerve_walking_reconstruction_lift (@nerve_walking_cube_cat C k) (@CubicalLevel_cat C k)
        (@nerve_walking_cube_decode C k) (@nerve_walking_cube_encode C k) p) n;

symbol nerve_walking_cube_iso (C : Cat) (n : τ Nat_grpd)
  : τ (IsoEvidence Cat_cat (@nerve_walking_cube_cat C n) (@CubicalLevel_cat C n))
≔ @iso_evidence_intro Cat_cat (@nerve_walking_cube_cat C n) (@CubicalLevel_cat C n)
    (@nerve_walking_cube_decode C n) (@nerve_walking_cube_encode C n)
    (@nerve_walking_cube_retraction C n) (@nerve_walking_cube_reconstruction C n);
