/*
  Native nerve construction and laws.
  Audited source: native_geometric_endpoint_laws.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_tensor_axis_naturality;
require open emdash.emdash3_2_native_cube_word_cases;

symbol native_tensor_retain_first_axis [A B : Cat] (a : τ (Obj A))
 : τ (@= (Functor B A)
    (@comp_cat_fapp0 _ _ _ (native_tensor_retain_first_func A B)
      (fapp0 (gray_coevaluation_R_func A B) a))
    (@Const_func B A a))
≔ @eq_trans _ _ _ _
    (@native_tensor_first_axis_target A B A a (native_tensor_retain_first_func A B))
    (@eq_ap (Functor A (GrayHom_lax B A)) (Functor B A) (λ K, fapp0 K a)
      _ _ (@gray_curry_uncurry_R_at A B A
        (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B A)
          (@comp_cat_fapp0 _ _ _ (Functor_cart_include B A) (@Const_func_func B A)))));

// This path compares whole maps Q_p -> Q_(n+1), not only their vertices.
symbol GeometricEndpointPath (p n : τ Nat_grpd)
 (F : τ (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n)))
 (a : τ (Obj WalkingArrow_cat)) : Grpd
≔ @= (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat (succ n)))
    (@comp_cat_fapp0 _ _ _ (native_geometric_keep_map p n F)
      (nerve_geometric_first_face_shape p a))
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_first_face_shape n a) F);

symbol GeometricEndpointLawType (p n : τ Nat_grpd) : Grpd
≔ @Pi_grpd (Functor (nerve_geometric_shape_cat p) (nerve_geometric_shape_cat n))
    (λ F, @Pi_grpd (Obj WalkingArrow_cat) (λ a, GeometricEndpointPath p n F a));

symbol native_geometric_endpoint_naturality (p n : τ Nat_grpd)
 : τ (GeometricEndpointLawType p n)
≔ @nat_elim
    (λ p : τ Nat_grpd, @Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricEndpointLawType p n))
    (λ n : τ Nat_grpd,
      @nat_elim (λ n : τ Nat_grpd, GeometricEndpointLawType zero n)
        (λ F : τ (Functor Terminal_cat Terminal_cat), λ a : τ (Obj WalkingArrow_cat), @eq_refl _ _)
        (λ n : τ Nat_grpd, λ _ : τ (GeometricEndpointLawType zero n),
          λ F : τ (Functor Terminal_cat (nerve_geometric_shape_cat (succ n))),
          λ a : τ (Obj WalkingArrow_cat), @eq_refl _ _) n)
    (λ p : τ Nat_grpd,
      λ _ : τ (@Pi_grpd Nat_grpd (λ n : τ Nat_grpd, GeometricEndpointLawType p n)),
      λ n : τ Nat_grpd,
        @nat_elim (λ n : τ Nat_grpd, GeometricEndpointLawType (succ p) n)
          (λ F : τ (Functor (nerve_geometric_shape_cat (succ p)) Terminal_cat),
            λ a : τ (Obj WalkingArrow_cat),
              @native_tensor_retain_first_axis WalkingArrow_cat (nerve_geometric_shape_cat (succ p)) a)
          (λ n : τ Nat_grpd, λ _ : τ (GeometricEndpointLawType (succ p) n),
            λ F : τ (Functor (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n))),
            λ a : τ (Obj WalkingArrow_cat),
              @native_tensor_first_axis_naturality WalkingArrow_cat
                (nerve_geometric_shape_cat (succ p)) (nerve_geometric_shape_cat (succ n)) F a) n) p n;
