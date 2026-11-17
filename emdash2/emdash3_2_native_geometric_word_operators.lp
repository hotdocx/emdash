/*
  Native nerve construction and laws.
  Audited source: native_geometric_word_operators.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_walking_face_words;

symbol nerve_profile_precompose [B D C : Cat] (F : τ (Functor B D))
  : τ (Functor (GrayHom_lax D C) (GrayHom_lax B C))
≔ @comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B C)
    (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D C F) (@grayhom_lax_include_func D C));

symbol nerve_tensor_right_map [A B D : Cat] (F : τ (Functor B D))
  : τ (Functor (GrayTensor_R A B) (GrayTensor_R A D))
≔ @gray_uncurry_R A B (GrayTensor_R A D)
    (@comp_cat_fapp0 A (GrayHom_lax D (GrayTensor_R A D)) (GrayHom_lax B (GrayTensor_R A D))
      (@nerve_profile_precompose B D (GrayTensor_R A D) F)
      (gray_coevaluation_R_func A D));

// Whole right-curried specification keeps the original map F.
symbol nerve_tensor_right_curried [A B D : Cat] (F : τ (Functor B D))
  : τ (@= (Functor A (GrayHom_lax B (GrayTensor_R A D)))
      (@gray_curry_R A B (GrayTensor_R A D) (@nerve_tensor_right_map A B D F))
      (@comp_cat_fapp0 A (GrayHom_lax D (GrayTensor_R A D)) (GrayHom_lax B (GrayTensor_R A D))
        (@nerve_profile_precompose B D (GrayTensor_R A D) F) (gray_coevaluation_R_func A D)))
≔ @gray_curry_uncurry_R_at A B (GrayTensor_R A D)
    (@comp_cat_fapp0 A (GrayHom_lax D (GrayTensor_R A D)) (GrayHom_lax B (GrayTensor_R A D))
      (@nerve_profile_precompose B D (GrayTensor_R A D) F) (gray_coevaluation_R_func A D));

// The selected endpoint varies through a whole walking-arrow functor.
symbol nerve_geometric_first_face_shape_func (n : τ Nat_grpd)
  : τ (Functor WalkingArrow_cat
      (Functor_cat (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat (succ n))))
≔ @nat_elim
    (λ k : τ Nat_grpd, Functor WalkingArrow_cat
      (Functor_cat (nerve_geometric_shape_cat k) (nerve_geometric_shape_cat (succ k))))
    (@comp_cat_fapp0 WalkingArrow_cat (Functor_cart_cat Terminal_cat WalkingArrow_cat)
      (Functor_cat Terminal_cat WalkingArrow_cat)
      (Functor_cart_include Terminal_cat WalkingArrow_cat) (@Const_func_func Terminal_cat WalkingArrow_cat))
    (λ k : τ Nat_grpd,
      λ _ : τ (Functor WalkingArrow_cat
        (Functor_cat (nerve_geometric_shape_cat k) (nerve_geometric_shape_cat (succ k)))),
      @comp_cat_fapp0 WalkingArrow_cat (GrayHom_lax (GrayCubePos_R k) (GrayCubePos_R (succ k)))
        (Functor_cat (GrayCubePos_R k) (GrayCubePos_R (succ k)))
        (@grayhom_lax_include_func (GrayCubePos_R k) (GrayCubePos_R (succ k)))
        (gray_coevaluation_R_func WalkingArrow_cat (GrayCubePos_R k))) n;

symbol nerve_geometric_first_face_shape (n : τ Nat_grpd) (a : τ (Obj WalkingArrow_cat))
  : τ (Functor (nerve_geometric_shape_cat n) (nerve_geometric_shape_cat (succ n)))
≔ fapp0 (nerve_geometric_first_face_shape_func n) a;

// Retain the first factor and discard the second, using actual right uncurry.
symbol native_tensor_retain_first_func (A B : Cat)
 : τ (Functor (GrayTensor_R A B) A)
≔ @gray_uncurry_R A B A
    (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B A)
      (@comp_cat_fapp0 _ _ _ (Functor_cart_include B A) (@Const_func_func B A)));

symbol GeometricKeepMapType (p n : τ Nat_grpd) : Grpd
≔ Function_grpd
    (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
    (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n)));

// Tensor a map by I using the actual zero/positive shape presentations.
// Zero cases use point/projection maps; no I-tensor-1 category fold is added.
symbol native_geometric_keep_map (p n : τ Nat_grpd) : τ (GeometricKeepMapType p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricKeepMapType p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, GeometricKeepMapType zero n)
        (λ F : τ (Functor Terminal_cat Terminal_cat), @id_func WalkingArrow_cat)
        (λ k : τ Nat_grpd, λ _ : τ (GeometricKeepMapType zero k),
          λ F : τ (Functor Terminal_cat (nerve_geometric_shape_cat (succ k))),
            @nerve_left_coordinate_diagram WalkingArrow_cat (nerve_geometric_shape_cat (succ k))
              (fapp0 F Terminal_obj)) n)
    (λ k : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricKeepMapType k n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, GeometricKeepMapType (succ k) n)
          (λ F : τ (Functor (nerve_geometric_shape_cat (succ k)) Terminal_cat),
            native_tensor_retain_first_func WalkingArrow_cat (nerve_geometric_shape_cat (succ k)))
          (λ m : τ Nat_grpd, λ _ : τ (GeometricKeepMapType (succ k) m),
            λ F : τ (Functor (nerve_geometric_shape_cat (succ k)) (nerve_geometric_shape_cat (succ m))),
              @nerve_tensor_right_map WalkingArrow_cat (nerve_geometric_shape_cat (succ k))
                (nerve_geometric_shape_cat (succ m)) F) n) p n;
