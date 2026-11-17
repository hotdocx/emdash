/*
  Native nerve construction and laws.
  Audited source: native_join_face_keep.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_face_comparison_types;

symbol native_join_keep_change_encoders [S P : Cat] (j : τ (Functor S P))
 (H J : τ (Functor Cat_cart Cat_cart))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H (native_oplax_diagram_coeff P)))
 (V : τ (@StrictTransfor Cat_cart Cat_cart J (native_oplax_diagram_coeff S)))
 (W : τ (@StrictTransfor Cat_cart Cat_cart H J))
 (U1 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_step_coeff H)
     (native_oplax_diagram_coeff (native_join_cone_cat P))))
 (V1 : τ (@StrictTransfor Cat_cart Cat_cart (native_simplex_step_coeff J)
     (native_oplax_diagram_coeff (native_join_cone_cat S))))
 (u1 : τ (@= (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat P))) U1
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_simplex_step_coeff (native_oplax_diagram_coeff P))
      (native_oplax_diagram_coeff (native_join_cone_cat P)) (native_join_realizer_cart P)
      (@native_simplex_step_transfor H (native_oplax_diagram_coeff P) U))))
 (v1 : τ (@= (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff J)
      (native_oplax_diagram_coeff (native_join_cone_cat S))) V1
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff J)
      (native_simplex_step_coeff (native_oplax_diagram_coeff S))
      (native_oplax_diagram_coeff (native_join_cone_cat S)) (native_join_realizer_cart S)
      (@native_simplex_step_transfor J (native_oplax_diagram_coeff S) V))))
 (previous : τ (@= (Hom NativeSimplexCoefficientCat H (native_oplax_diagram_coeff S))
    (@comp_fapp0 NativeSimplexCoefficientCat H (native_oplax_diagram_coeff P) (native_oplax_diagram_coeff S)
      (@native_oplax_shape_reindex S P j) U)
    (@comp_fapp0 NativeSimplexCoefficientCat H J (native_oplax_diagram_coeff S) V W)))
 : τ (@= (Hom NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat S)))
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat P)) (native_oplax_diagram_coeff (native_join_cone_cat S))
      (@native_oplax_shape_reindex (native_join_cone_cat S) (native_join_cone_cat P)
        (@join_map_func Terminal_cat S Terminal_cat P (@id_func Terminal_cat) j)) U1)
    (@comp_fapp0 NativeSimplexCoefficientCat (native_simplex_step_coeff H) (native_simplex_step_coeff J)
      (native_oplax_diagram_coeff (native_join_cone_cat S)) V1 (@native_simplex_step_transfor H J W)))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison NativeSimplexCoefficientCat (native_simplex_step_coeff H)
      (native_oplax_diagram_coeff (native_join_cone_cat P)) (native_oplax_diagram_coeff (native_join_cone_cat S))
      (@native_oplax_shape_reindex (native_join_cone_cat S) (native_join_cone_cat P)
        (@join_map_func Terminal_cat S Terminal_cat P (@id_func Terminal_cat) j)) _ _ u1)
    (@eq_trans _ _ _ _ (@native_join_keep_comparison_path S P j H J U V W previous)
      (@eq_sym _ _ _ (@native_join_precompose_comparison NativeSimplexCoefficientCat
        (native_simplex_step_coeff H) (native_simplex_step_coeff J)
        (native_oplax_diagram_coeff (native_join_cone_cat S)) (@native_simplex_step_transfor H J W) _ _ v1)));

symbol NativeJoinKeepComparisonLaw (p n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (Functor (native_join_simplex_shape p) (native_join_simplex_shape n)) (λ j,
    @Pi_grpd (NativeFaceCoeff p n) (λ U,
      Function_grpd (@NativeJoinFaceComparison p n j U)
        (@NativeJoinFaceComparison (succ p) (succ n) (native_join_successor_map p n j)
          (native_simplex_keep_coeff p n U))));

symbol native_join_keep_face_comparison (p n : τ Nat_grpd) : τ (NativeJoinKeepComparisonLaw p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeJoinKeepComparisonLaw p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, NativeJoinKeepComparisonLaw zero n)
        (λ j : τ (Functor (native_join_simplex_shape zero) (native_join_simplex_shape zero)),
        λ U : τ (NativeFaceCoeff zero zero), λ previous : τ (@NativeJoinFaceComparison zero zero j U),
          @native_join_keep_change_encoders (native_join_simplex_shape zero) (native_join_simplex_shape zero) j
            (native_simplex_coeff zero) (native_simplex_coeff zero)
            (native_join_simplex_encoder_coeff zero) (native_join_simplex_encoder_coeff zero) U
            (native_join_simplex_encoder_coeff (succ zero)) (native_join_simplex_encoder_coeff (succ zero))
            native_terminal_join_walking_unit native_terminal_join_walking_unit previous)
        (λ k : τ Nat_grpd, λ _ : τ (NativeJoinKeepComparisonLaw zero k),
          (λ j : τ (Functor (native_join_simplex_shape zero) (native_join_simplex_shape (succ k))),
        λ U : τ (NativeFaceCoeff zero (succ k)), λ previous : τ (@NativeJoinFaceComparison zero (succ k) j U),
          @native_join_keep_change_encoders (native_join_simplex_shape zero) (native_join_simplex_shape (succ k)) j
            (native_simplex_coeff (succ k)) (native_simplex_coeff zero)
            (native_join_simplex_encoder_coeff (succ k)) (native_join_simplex_encoder_coeff zero) U
            (native_join_simplex_encoder_coeff (succ (succ k))) (native_join_simplex_encoder_coeff (succ zero))
            (@eq_refl _ _) native_terminal_join_walking_unit previous)) n)
    (λ h : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, NativeJoinKeepComparisonLaw h n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, NativeJoinKeepComparisonLaw (succ h) n)
          (λ j : τ (Functor (native_join_simplex_shape (succ h)) (native_join_simplex_shape zero)),
        λ U : τ (NativeFaceCoeff (succ h) zero), λ previous : τ (@NativeJoinFaceComparison (succ h) zero j U),
          @native_join_keep_change_encoders (native_join_simplex_shape (succ h)) (native_join_simplex_shape zero) j
            (native_simplex_coeff zero) (native_simplex_coeff (succ h))
            (native_join_simplex_encoder_coeff zero) (native_join_simplex_encoder_coeff (succ h)) U
            (native_join_simplex_encoder_coeff (succ zero)) (native_join_simplex_encoder_coeff (succ (succ h)))
            native_terminal_join_walking_unit (@eq_refl _ _) previous)
          (λ k : τ Nat_grpd, λ _ : τ (NativeJoinKeepComparisonLaw (succ h) k),
            (λ j : τ (Functor (native_join_simplex_shape (succ h)) (native_join_simplex_shape (succ k))),
        λ U : τ (NativeFaceCoeff (succ h) (succ k)), λ previous : τ (@NativeJoinFaceComparison (succ h) (succ k) j U),
          @native_join_keep_change_encoders (native_join_simplex_shape (succ h)) (native_join_simplex_shape (succ k)) j
            (native_simplex_coeff (succ k)) (native_simplex_coeff (succ h))
            (native_join_simplex_encoder_coeff (succ k)) (native_join_simplex_encoder_coeff (succ h)) U
            (native_join_simplex_encoder_coeff (succ (succ k))) (native_join_simplex_encoder_coeff (succ (succ h)))
            (@eq_refl _ _) (@eq_refl _ _) previous)) n) p n;
