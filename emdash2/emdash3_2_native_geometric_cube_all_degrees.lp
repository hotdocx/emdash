/*
  Native nerve construction and laws.
  Audited source: native_geometric_cube_all_degrees.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_zero;
require open emdash.emdash3_2_native_reverse_geometric_maps;

// Independent geometric shapes: terminal in degree zero, the existing
// fixed-bracketing positive Gray cubes in every successor degree.
symbol nerve_geometric_shape_cat (n : τ Nat_grpd) : Cat
≔ @nat_elim (λ _ : τ Nat_grpd, Obj Cat_cat) Terminal_cat
    (λ k : τ Nat_grpd, λ _ : Cat, @GrayCubePos_R k) n;

symbol nerve_geometric_cube_cat (C : Cat) (n : τ Nat_grpd) : Cat
≔ Functor_oplax_cat (nerve_geometric_shape_cat n) C;

symbol nerve_geometric_cube_decode (C : Cat) (n : τ Nat_grpd)
  : τ (Functor (nerve_geometric_cube_cat C n) (@CubicalLevel_cat C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (nerve_geometric_cube_cat C k) (@CubicalLevel_cat C k))
    (nerve_geometric_zero_decode C)
    (λ k : τ Nat_grpd,
      λ _ : τ (Functor (nerve_geometric_cube_cat C k) (@CubicalLevel_cat C k)),
      nerve_geometric_positive_decode C k) n;

symbol nerve_geometric_cube_encode (C : Cat) (n : τ Nat_grpd)
  : τ (Functor (@CubicalLevel_cat C n) (nerve_geometric_cube_cat C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor (@CubicalLevel_cat C k) (nerve_geometric_cube_cat C k))
    (nerve_geometric_zero_encode C)
    (λ k : τ Nat_grpd,
      λ _ : τ (Functor (@CubicalLevel_cat C k) (nerve_geometric_cube_cat C k)),
      nerve_geometric_positive_encode C k) n;
