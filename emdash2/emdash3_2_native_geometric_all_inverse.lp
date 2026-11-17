/*
  Native nerve construction and laws.
  Audited source: native_geometric_all_inverse.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_positive_inverses;
require open emdash.emdash3_2_native_geometric_cube_all_degrees;
require open emdash.emdash3_2_native_geometric_zero_inverse;

symbol NerveGeometricCubeBeta (C : Cat) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (nerve_geometric_cube_cat C n) (nerve_geometric_cube_cat C n))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_cube_encode C n) (nerve_geometric_cube_decode C n))
    (@id_func (nerve_geometric_cube_cat C n));

symbol NerveGeometricCubeEta (C : Cat) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C n))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_cube_decode C n) (nerve_geometric_cube_encode C n))
    (@id_func (CubicalLevel_cat C n));

symbol NerveGeometricCubeLaws (C : Cat) (n : τ Nat_grpd) : Grpd
≔ Product_grpd (NerveGeometricCubeBeta C n) (NerveGeometricCubeEta C n);

symbol nerve_geometric_cube_laws (C : Cat) (n : τ Nat_grpd)
 : τ (NerveGeometricCubeLaws C n)
≔ @nat_elim (λ k : τ Nat_grpd, NerveGeometricCubeLaws C k)
    (Struct_sigma (nerve_geometric_zero_encode_decode C) (nerve_geometric_zero_decode_encode C))
    (λ k : τ Nat_grpd, λ _ : τ (NerveGeometricCubeLaws C k),
      @Struct_sigma (NerveGeometricCubeBeta C (succ k))
        (λ _ : τ (NerveGeometricCubeBeta C (succ k)), NerveGeometricCubeEta C (succ k))
        (@iso_evidence_left Cat_cat _ _ (nerve_geometric_positive_native_iso C k))
        (@iso_evidence_right Cat_cat _ _ (nerve_geometric_positive_native_iso C k))) n;

symbol nerve_geometric_cube_iso (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n))
≔ @iso_evidence_intro Cat_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n)
    (nerve_geometric_cube_decode C n) (nerve_geometric_cube_encode C n)
    (sigma_Fst (nerve_geometric_cube_laws C n)) (sigma_Snd (nerve_geometric_cube_laws C n));

symbol nerve_geometric_cube_omega_along (C : Cat) (n : τ Nat_grpd)
 : τ (@OmegaEquivAlong Cat_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n)
      (nerve_geometric_cube_decode C n))
≔ @iso_evidence_omega_along Cat_cat (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n)
    (nerve_geometric_cube_iso C n);
