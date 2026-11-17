/*
  Native nerve construction and laws.
  Audited source: native_left_curry_parameter_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_postcomposition_parameters;

symbol native_oplax_fixed_prepost [I J A B : Cat]
 (F : τ (Functor I J)) (H : τ (Functor A B))
 : τ (@= (Functor (Functor_oplax_cat J A) (Functor_oplax_cat I B))
    (@comp_cat_fapp0 _ _ _ (@nerve_oplax_postcomp_func I A B H) (@oplax_precomp_func I J A F))
    (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func I J B F) (@nerve_oplax_postcomp_func J A B H)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_odd_comp_path _ _ _
      (@comp_cat_con_func (OddDual_cat I) (OddDual_cat J) (OddDual_cat A) (@OddDual_func I J F))
      (@comp_cat_cov_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat B) (@OddDual_func A B H))))
    (@eq_trans _ _ _ _
      (@eq_ap (Functor (Functor_cat (OddDual_cat J) (OddDual_cat A)) (Functor_cat (OddDual_cat I) (OddDual_cat B)))
        (Functor (Functor_oplax_cat J A) (Functor_oplax_cat I B))
        (λ K, @OddDual_func _ _ K) _ _
        (@nerve_fixed_prepost_path (OddDual_cat I) (OddDual_cat J) (OddDual_cat A) (OddDual_cat B)
          (@OddDual_func I J F) (@OddDual_func A B H)))
      (@nerve_odd_comp_path _ _ _
        (@comp_cat_cov_func (OddDual_cat J) (OddDual_cat A) (OddDual_cat B) (@OddDual_func A B H))
        (@comp_cat_con_func (OddDual_cat I) (OddDual_cat J) (OddDual_cat B) (@OddDual_func I J F))));

symbol native_left_curry_source_path [A B D C : Cat] (F : τ (Functor B D))
 : τ (@= (Functor (Functor_oplax_cat (GrayTensor_R A D) C)
      (Functor_oplax_cat B (Functor_oplax_cat A C)))
    (@comp_cat_fapp0 _ _ _ (nerve_left_curry_func A B C)
      (@oplax_precomp_func (GrayTensor_R A B) (GrayTensor_R A D) C (@nerve_tensor_right_map A B D F)))
    (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func B D (Functor_oplax_cat A C) F)
      (nerve_left_curry_func A D C)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_oplax_cat (GrayTensor_R A D) C)
        (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A B)) (Functor_oplax_cat A C)))
      (Functor (Functor_oplax_cat (GrayTensor_R A D) C) (Functor_oplax_cat B (Functor_oplax_cat A C)))
      (λ K, @comp_cat_fapp0 _ _ _
        (@oplax_precomp_func B (Functor_oplax_cat A (GrayTensor_R A B)) (Functor_oplax_cat A C)
          (nerve_left_coevaluation_func A B)) K)
      _ _ (@native_oplax_postcomposition_source_path A (GrayTensor_R A B) (GrayTensor_R A D) C
        (@nerve_tensor_right_map A B D F)))
    (@eq_trans _ _ _ _
      (@eq_ap
        (Functor (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A D)) (Functor_oplax_cat A C))
          (Functor_oplax_cat B (Functor_oplax_cat A C)))
        (Functor (Functor_oplax_cat (GrayTensor_R A D) C) (Functor_oplax_cat B (Functor_oplax_cat A C)))
        (λ K, @comp_cat_fapp0 _ _ _ K (nerve_oplax_postcomposition_func A (GrayTensor_R A D) C))
        _ _ (@nerve_oplax_precomp_comp_path B (Functor_oplax_cat A (GrayTensor_R A B))
          (Functor_oplax_cat A (GrayTensor_R A D)) (Functor_oplax_cat A C)
          (nerve_left_coevaluation_func A B)
          (@nerve_oplax_postcomp_func A (GrayTensor_R A B) (GrayTensor_R A D) (@nerve_tensor_right_map A B D F))))
      (@eq_trans _ _ _ _
        (@eq_ap (Functor B (Functor_oplax_cat A (GrayTensor_R A D)))
          (Functor (Functor_oplax_cat (GrayTensor_R A D) C) (Functor_oplax_cat B (Functor_oplax_cat A C)))
          (λ K, @comp_cat_fapp0 _ _ _
            (@oplax_precomp_func B (Functor_oplax_cat A (GrayTensor_R A D)) (Functor_oplax_cat A C) K)
            (nerve_oplax_postcomposition_func A (GrayTensor_R A D) C))
          _ _ (@native_left_coevaluation_naturality A B D F))
        (@eq_ap
          (Functor (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A D)) (Functor_oplax_cat A C))
            (Functor_oplax_cat B (Functor_oplax_cat A C)))
          (Functor (Functor_oplax_cat (GrayTensor_R A D) C) (Functor_oplax_cat B (Functor_oplax_cat A C)))
          (λ K, @comp_cat_fapp0 _ _ _ K (nerve_oplax_postcomposition_func A (GrayTensor_R A D) C))
          _ _ (@eq_sym _ _ _ (@nerve_oplax_precomp_comp_path B D
            (Functor_oplax_cat A (GrayTensor_R A D)) (Functor_oplax_cat A C)
            F (nerve_left_coevaluation_func A D))))));

symbol native_left_curry_target_path [A B C D : Cat] (F : τ (Functor C D))
 : τ (@= (Functor (Functor_oplax_cat (GrayTensor_R A B) C)
      (Functor_oplax_cat B (Functor_oplax_cat A D)))
    (@comp_cat_fapp0 _ _ _
      (@nerve_oplax_postcomp_func B (Functor_oplax_cat A C) (Functor_oplax_cat A D)
        (@nerve_oplax_postcomp_func A C D F))
      (nerve_left_curry_func A B C))
    (@comp_cat_fapp0 _ _ _ (nerve_left_curry_func A B D)
      (@nerve_oplax_postcomp_func (GrayTensor_R A B) C D F)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A B)) (Functor_oplax_cat A C))
        (Functor_oplax_cat B (Functor_oplax_cat A D)))
      (Functor (Functor_oplax_cat (GrayTensor_R A B) C) (Functor_oplax_cat B (Functor_oplax_cat A D)))
      (λ K, @comp_cat_fapp0 _ _ _ K (nerve_oplax_postcomposition_func A (GrayTensor_R A B) C))
      _ _ (@native_oplax_fixed_prepost B (Functor_oplax_cat A (GrayTensor_R A B))
        (Functor_oplax_cat A C) (Functor_oplax_cat A D)
        (nerve_left_coevaluation_func A B) (@nerve_oplax_postcomp_func A C D F)))
    (@eq_ap
      (Functor (Functor_oplax_cat (GrayTensor_R A B) C)
        (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A B)) (Functor_oplax_cat A D)))
      (Functor (Functor_oplax_cat (GrayTensor_R A B) C) (Functor_oplax_cat B (Functor_oplax_cat A D)))
      (λ K, @comp_cat_fapp0 _ _ _
        (@oplax_precomp_func B (Functor_oplax_cat A (GrayTensor_R A B)) (Functor_oplax_cat A D)
          (nerve_left_coevaluation_func A B)) K)
      _ _ (@native_oplax_postcomposition_target_path A (GrayTensor_R A B) C D F));
