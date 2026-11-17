/*
  Native nerve construction and laws.
  Audited source: native_left_curry_first_axis.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_target_naturality;
require open emdash.emdash3_2_native_postcomposition_laxity;
require open emdash.emdash3_2_native_cube_evaluation_views;
require open emdash.emdash3_2_native_postcomposition_evaluation_core;

symbol native_oplax_postcomposition_evaluation_path [I A C : Cat] (i : τ (Obj I))
 : τ (@= (Functor (Functor_oplax_cat A C) (Functor_oplax_cat (Functor_oplax_cat I A) C))
    (@comp_cat_fapp0 _ _ _
      (@nerve_oplax_postcomp_func (Functor_oplax_cat I A) (Functor_oplax_cat I C) C
        (@diagram_oplax_evaluation_at_func I C i))
      (nerve_oplax_postcomposition_func I A C))
    (@oplax_precomp_func (Functor_oplax_cat I A) A C (@diagram_oplax_evaluation_at_func I A i)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_odd_comp_path _ _ _
      (nerve_lax_postcomposition_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat C))
      (@comp_cat_cov_func (Functor_cat (OddDual_cat I) (OddDual_cat A))
        (Functor_cat (OddDual_cat I) (OddDual_cat C)) (OddDual_cat C)
        (@fapp0_func (OddDual_cat I) (OddDual_cat C) i))))
    (@eq_ap
      (Functor (Functor_cat (OddDual_cat A) (OddDual_cat C))
        (Functor_cat (Functor_cat (OddDual_cat I) (OddDual_cat A)) (OddDual_cat C)))
      (Functor (Functor_oplax_cat A C) (Functor_oplax_cat (Functor_oplax_cat I A) C))
      (λ H, @OddDual_func _ _ H) _ _
      (@native_lax_postcomposition_evaluation_path (OddDual_cat I) (OddDual_cat A) (OddDual_cat C) i));

// This complete B-functor is a fixed component of existing whole double exchange.
symbol native_left_coevaluation_first_axis [A B : Cat] (a : τ (Obj A))
 : τ (@= (Functor B (GrayTensor_R A B))
    (@comp_cat_fapp0 _ _ _ (@diagram_oplax_evaluation_at_func A (GrayTensor_R A B) a)
      (nerve_left_coevaluation_func A B))
    (fapp0 (gray_coevaluation_R_func A B) a))
≔ @eq_ap (Functor A (Functor_cat B (GrayTensor_R A B))) (Functor B (GrayTensor_R A B))
    (λ H, fapp0 H a) _ _
    (@native_family_double_lax A B (GrayTensor_R A B)
      (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func B (GrayTensor_R A B))
        (gray_coevaluation_R_func A B)));

symbol native_left_curry_first_axis [A B C : Cat] (a : τ (Obj A))
 : τ (@= (Functor (Functor_oplax_cat (GrayTensor_R A B) C) (Functor_oplax_cat B C))
    (@comp_cat_fapp0 _ _ _
      (@nerve_oplax_postcomp_func B (Functor_oplax_cat A C) C
        (@diagram_oplax_evaluation_at_func A C a))
      (nerve_left_curry_func A B C))
    (@oplax_precomp_func B (GrayTensor_R A B) C (fapp0 (gray_coevaluation_R_func A B) a)))
≔ @eq_trans _ _ _ _
    (@eq_ap
      (Functor (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A B)) (Functor_oplax_cat A C))
        (Functor_oplax_cat B C))
      (Functor (Functor_oplax_cat (GrayTensor_R A B) C) (Functor_oplax_cat B C))
      (λ H, @comp_cat_fapp0 _ _ _ H (nerve_oplax_postcomposition_func A (GrayTensor_R A B) C))
      _ _ (@native_oplax_fixed_prepost B (Functor_oplax_cat A (GrayTensor_R A B))
        (Functor_oplax_cat A C) C (nerve_left_coevaluation_func A B)
        (@diagram_oplax_evaluation_at_func A C a)))
    (@eq_trans _ _ _ _
      (@eq_ap
        (Functor (Functor_oplax_cat (GrayTensor_R A B) C)
          (Functor_oplax_cat (Functor_oplax_cat A (GrayTensor_R A B)) C))
        (Functor (Functor_oplax_cat (GrayTensor_R A B) C) (Functor_oplax_cat B C))
        (λ H, @comp_cat_fapp0 _ _ _
          (@oplax_precomp_func B (Functor_oplax_cat A (GrayTensor_R A B)) C (nerve_left_coevaluation_func A B)) H)
        _ _ (@native_oplax_postcomposition_evaluation_path A (GrayTensor_R A B) C a))
      (@eq_trans _ _ _ _
        (@nerve_oplax_precomp_comp_path B (Functor_oplax_cat A (GrayTensor_R A B)) (GrayTensor_R A B) C
          (nerve_left_coevaluation_func A B) (@diagram_oplax_evaluation_at_func A (GrayTensor_R A B) a))
        (@eq_ap (Functor B (GrayTensor_R A B))
          (Functor (Functor_oplax_cat (GrayTensor_R A B) C) (Functor_oplax_cat B C))
          (λ H, @oplax_precomp_func B (GrayTensor_R A B) C H) _ _
          (@native_left_coevaluation_first_axis A B a))));
