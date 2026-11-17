/*
  Native nerve construction and laws.
  Audited source: native_simplex_inverse_skeleton.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_iso_evidence_constructors;
require open emdash.emdash3_2_strict_functor_actions;
require open emdash.emdash3_2_gray_transformation_graph;
require open emdash.emdash3_2_native_join_recursive_decoder;

symbol NativeSimplexCoefficientCat : Cat
≔ Functor_cart_cat Cat_cart Cat_cart;

symbol NativeSimplexCoefficientBeta (n : τ Nat_grpd) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_simplex_positive_coeff n) (native_simplex_positive_coeff n))
    (@comp_fapp0 NativeSimplexCoefficientCat _ _ _
      (native_positive_join_decoder n) (native_positive_join_encoder n))
    (@id NativeSimplexCoefficientCat (native_simplex_positive_coeff n));

symbol NativeSimplexCoefficientEta (n : τ Nat_grpd) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_oplax_diagram_coeff (native_positive_join_shape n))
      (native_oplax_diagram_coeff (native_positive_join_shape n)))
    (@comp_fapp0 NativeSimplexCoefficientCat _ _ _
      (native_positive_join_encoder n) (native_positive_join_decoder n))
    (@id NativeSimplexCoefficientCat (native_oplax_diagram_coeff (native_positive_join_shape n)));

symbol NativeSimplexCoefficientLaws (n : τ Nat_grpd) : Grpd
≔ Product_grpd (NativeSimplexCoefficientBeta n) (NativeSimplexCoefficientEta n);

symbol NativeTerminalJoinBeta (S : Cat) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_simplex_step_coeff (native_oplax_diagram_coeff S))
      (native_simplex_step_coeff (native_oplax_diagram_coeff S)))
    (@comp_fapp0 NativeSimplexCoefficientCat _ _ _
      (native_join_reverse_cart S) (native_join_realizer_cart S))
    (@id NativeSimplexCoefficientCat (native_simplex_step_coeff (native_oplax_diagram_coeff S)));

symbol NativeTerminalJoinEta (S : Cat) : Grpd
≔ @= (Hom NativeSimplexCoefficientCat
      (native_oplax_diagram_coeff (native_join_cone_cat S))
      (native_oplax_diagram_coeff (native_join_cone_cat S)))
    (@comp_fapp0 NativeSimplexCoefficientCat _ _ _
      (native_join_realizer_cart S) (native_join_reverse_cart S))
    (@id NativeSimplexCoefficientCat (native_oplax_diagram_coeff (native_join_cone_cat S)));

symbol NativeTerminalJoinLaws (S : Cat) : Grpd
≔ Product_grpd (NativeTerminalJoinBeta S) (NativeTerminalJoinEta S);

symbol native_terminal_join_iso_from_laws (S : Cat) (p : τ (NativeTerminalJoinLaws S))
 : τ (IsoEvidence NativeSimplexCoefficientCat
       (native_simplex_step_coeff (native_oplax_diagram_coeff S))
       (native_oplax_diagram_coeff (native_join_cone_cat S)))
≔ @iso_evidence_intro NativeSimplexCoefficientCat _ _
    (native_join_realizer_cart S) (native_join_reverse_cart S)
    (sigma_Fst p) (sigma_Snd p);

symbol native_simplex_coefficient_iso_from_laws (n : τ Nat_grpd)
 (p : τ (NativeSimplexCoefficientLaws n))
 : τ (IsoEvidence NativeSimplexCoefficientCat (native_simplex_positive_coeff n)
       (native_oplax_diagram_coeff (native_positive_join_shape n)))
≔ @iso_evidence_intro NativeSimplexCoefficientCat _ _
    (native_positive_join_encoder n) (native_positive_join_decoder n)
    (sigma_Fst p) (sigma_Snd p);

symbol native_simplex_coefficient_step_evidence (n : τ Nat_grpd)
 (p : τ (NativeSimplexCoefficientLaws n))
 (j : τ (NativeTerminalJoinLaws (native_positive_join_shape n)))
 : τ (IsoEvidence NativeSimplexCoefficientCat (native_simplex_positive_coeff (succ n))
       (native_oplax_diagram_coeff (native_positive_join_shape (succ n))))
≔ @iso_evidence_comp NativeSimplexCoefficientCat _ _ _
    (native_terminal_join_iso_from_laws (native_positive_join_shape n) j)
    (@iso_evidence_fmap NativeSimplexCoefficientCat NativeSimplexCoefficientCat
      native_simplex_step_operator _ _ (native_simplex_coefficient_iso_from_laws n p));

symbol native_simplex_coefficient_laws_from_core
 (base : τ (NativeSimplexCoefficientLaws zero))
 (join : τ (@Pi_grpd (Obj Cat_cat) (λ S : Cat, NativeTerminalJoinLaws S)))
 (n : τ Nat_grpd) : τ (NativeSimplexCoefficientLaws n)
≔ @nat_elim NativeSimplexCoefficientLaws base
    (λ k : τ Nat_grpd, λ p : τ (NativeSimplexCoefficientLaws k),
      let step ≔ native_simplex_coefficient_step_evidence k p (join (native_positive_join_shape k)) in
      @Struct_sigma (NativeSimplexCoefficientBeta (succ k))
        (λ _ : τ (NativeSimplexCoefficientBeta (succ k)), NativeSimplexCoefficientEta (succ k))
        (@iso_evidence_left NativeSimplexCoefficientCat _ _ step)
        (@iso_evidence_right NativeSimplexCoefficientCat _ _ step)) n;

// Fixed-C evaluation of the whole Cartesian coefficient comparison.
symbol native_simplex_coefficient_evaluate (C : Cat)
 : τ (Functor NativeSimplexCoefficientCat Cat_cat)
≔ @comp_cat_fapp0 _ _ _ Cat_cart_include
    (@comp_cat_fapp0 _ _ _ (@fapp0_func Cat_cart Cat_cart C)
      (Functor_cart_include Cat_cart Cat_cart));

symbol native_simplex_positive_iso_from_core
 (base : τ (NativeSimplexCoefficientLaws zero))
 (join : τ (@Pi_grpd (Obj Cat_cat) (λ S : Cat, NativeTerminalJoinLaws S)))
 (C : Cat) (n : τ Nat_grpd)
 : τ (IsoEvidence Cat_cat (native_simplex_cat C (succ n))
       (Functor_oplax_cat (native_positive_join_shape n) C))
≔ @iso_evidence_fmap NativeSimplexCoefficientCat Cat_cat (native_simplex_coefficient_evaluate C)
    _ _ (native_simplex_coefficient_iso_from_laws n
      (native_simplex_coefficient_laws_from_core base join n));
