/*
  Native nerve construction and laws.
  Audited source: native_geometric_positive_inverses.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_biclosed_interface;
require open emdash.emdash3_2_native_cube_reconstruction;
require open emdash.emdash3_2_native_walking_shift_inverses;

symbol NerveGeometricWalkingBeta (C : Cat) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (Functor_oplax_cat (GrayCubePos_R n) C) (Functor_oplax_cat (GrayCubePos_R n) C))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_to_geometric_positive n C)
      (nerve_geometric_positive_to_walking n C))
    (@id_func (Functor_oplax_cat (GrayCubePos_R n) C));

symbol NerveGeometricWalkingEta (C : Cat) (n : τ Nat_grpd) : Grpd
≔ @= (Functor (nerve_walking_cube_cat C (succ n)) (nerve_walking_cube_cat C (succ n)))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_positive_to_walking n C)
      (nerve_walking_to_geometric_positive n C))
    (@id_func (nerve_walking_cube_cat C (succ n)));

symbol NerveGeometricWalkingLaws (C : Cat) (n : τ Nat_grpd) : Grpd
≔ Product_grpd (NerveGeometricWalkingBeta C n) (NerveGeometricWalkingEta C n);

symbol nerve_walking_shift_iso (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)
       (nerve_walking_cube_cat C (succ n)))
≔ @iso_evidence_intro Cat_cat
    (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) n)
    (nerve_walking_cube_cat C (succ n))
    (nerve_walking_shift_func C n) (nerve_walking_unshift_func C n)
    (nerve_walking_unshift_shift_path C n) (nerve_walking_shift_unshift_path C n);

// Assemble only this successor's proof evidence. Every map is the original
// constructor in the geometric/walking recursions.
symbol nerve_geometric_walking_step_iso (n : τ Nat_grpd) (C : Cat)
 (p : τ (NerveGeometricWalkingLaws (Functor_oplax_cat WalkingArrow_cat C) n))
 : τ (IsoEvidence Cat_cat (Functor_oplax_cat (GrayCubePos_R (succ n)) C)
       (nerve_walking_cube_cat C (succ (succ n))))
≔ let inner : τ (IsoEvidence Cat_cat
      (Functor_oplax_cat (GrayCubePos_R n) (Functor_oplax_cat WalkingArrow_cat C))
      (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ n)))
      ≔ @iso_evidence_intro Cat_cat
          (Functor_oplax_cat (GrayCubePos_R n) (Functor_oplax_cat WalkingArrow_cat C))
          (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ n))
          (nerve_geometric_positive_to_walking n (Functor_oplax_cat WalkingArrow_cat C))
          (nerve_walking_to_geometric_positive n (Functor_oplax_cat WalkingArrow_cat C))
          (sigma_Fst p) (sigma_Snd p) in
  @iso_evidence_comp Cat_cat
    (Functor_oplax_cat (GrayCubePos_R (succ n)) C)
    (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ n))
    (nerve_walking_cube_cat C (succ (succ n)))
    (nerve_walking_shift_iso C (succ n))
    (@iso_evidence_comp Cat_cat
      (Functor_oplax_cat (GrayCubePos_R (succ n)) C)
      (Functor_oplax_cat (GrayCubePos_R n) (Functor_oplax_cat WalkingArrow_cat C))
      (nerve_walking_cube_cat (Functor_oplax_cat WalkingArrow_cat C) (succ n))
      inner (nerve_left_closure_iso WalkingArrow_cat (GrayCubePos_R n) C));

symbol nerve_geometric_walking_laws (n : τ Nat_grpd)
 : τ (@Pi_grpd (Obj Cat_cat) (λ C : Cat, NerveGeometricWalkingLaws C n))
≔ @nat_elim
    (λ k : τ Nat_grpd, @Pi_grpd (Obj Cat_cat) (λ C : Cat, NerveGeometricWalkingLaws C k))
    (λ C : Cat, Struct_sigma
      (@eq_refl (Functor (Functor_oplax_cat WalkingArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C))
        (@id_func (Functor_oplax_cat WalkingArrow_cat C)))
      (@eq_refl (Functor (Functor_oplax_cat WalkingArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C))
        (@id_func (Functor_oplax_cat WalkingArrow_cat C))))
    (λ k : τ Nat_grpd,
      λ p : τ (@Pi_grpd (Obj Cat_cat) (λ C : Cat, NerveGeometricWalkingLaws C k)),
      λ C : Cat,
        let step ≔ nerve_geometric_walking_step_iso k C (p (Functor_oplax_cat WalkingArrow_cat C)) in
        @Struct_sigma (NerveGeometricWalkingBeta C (succ k))
          (λ _ : τ (NerveGeometricWalkingBeta C (succ k)), NerveGeometricWalkingEta C (succ k))
          (@iso_evidence_left Cat_cat _ _ step) (@iso_evidence_right Cat_cat _ _ step)) n;

symbol nerve_geometric_walking_iso (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (Functor_oplax_cat (GrayCubePos_R n) C)
       (nerve_walking_cube_cat C (succ n)))
≔ @iso_evidence_intro Cat_cat (Functor_oplax_cat (GrayCubePos_R n) C)
    (nerve_walking_cube_cat C (succ n))
    (nerve_geometric_positive_to_walking n C) (nerve_walking_to_geometric_positive n C)
    (sigma_Fst (nerve_geometric_walking_laws n C)) (sigma_Snd (nerve_geometric_walking_laws n C));

// Compose with the already qualified native/iterated-walking equivalence.
symbol nerve_geometric_positive_native_iso (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (Functor_oplax_cat (GrayCubePos_R n) C) (CubicalLevel_cat C (succ n)))
≔ @iso_evidence_comp Cat_cat
    (Functor_oplax_cat (GrayCubePos_R n) C) (nerve_walking_cube_cat C (succ n))
    (CubicalLevel_cat C (succ n))
    (nerve_walking_cube_iso C (succ n)) (nerve_geometric_walking_iso C n);
