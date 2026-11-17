/*
  Native nerve construction and laws.
  Audited source: native_geometric_walking_factorization.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_cube_all_degrees;
require open emdash.emdash3_2_native_walking_face_words;
require open emdash.emdash3_2_native_geometric_face_words;

// The zero map is actual terminal evaluation; positive maps are the existing
// closure recursion. No native inverse or equality cast defines this map.
symbol native_geometric_to_walking (C : Cat) (n : τ Nat_grpd)
 : τ (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C n))
≔ @nat_elim
    (λ n : τ Nat_grpd, Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C n))
    (nerve_geometric_zero_decode C)
    (λ n : τ Nat_grpd,
      λ _ : τ (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C n)),
      nerve_geometric_positive_to_walking n C) n;

symbol native_geometric_decode_factorization (C : Cat) (n : τ Nat_grpd)
 : τ (@= (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n))
    (nerve_geometric_cube_decode C n)
    (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C n) (native_geometric_to_walking C n)))
≔ @nat_elim
    (λ n : τ Nat_grpd, @= (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n))
      (nerve_geometric_cube_decode C n)
      (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C n) (native_geometric_to_walking C n)))
    (@eq_refl _ _)
    (λ n : τ Nat_grpd,
      λ _ : τ (@= (Functor (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n))
        (nerve_geometric_cube_decode C n)
        (@comp_cat_fapp0 _ _ _ (nerve_walking_cube_decode C n) (native_geometric_to_walking C n))),
      @eq_refl _ _) n;

// Precise remaining comparison type only: no inhabitant or law is supplied.
symbol GeometricWalkingFaceLaw (C : Cat) (p n : τ Nat_grpd)
 (f : τ (CubeFaceCode p n)) : Grpd
≔ @= (Functor (nerve_geometric_cube_cat C n) (nerve_walking_cube_cat C p))
    (@comp_cat_fapp0 _ _ _ (@walking_cube_face_func C p n f) (native_geometric_to_walking C n))
    (@comp_cat_fapp0 _ _ _ (native_geometric_to_walking C p) (@geometric_cube_face_func C p n f));
