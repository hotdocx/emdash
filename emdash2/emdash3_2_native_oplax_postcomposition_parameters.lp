/*
  Native nerve construction and laws.
  Audited source: native_oplax_postcomposition_parameters.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_postcomposition_parameter_core;
require open emdash.emdash3_2_native_walking_append_paths;

symbol native_oplax_postcomposition_source_path [I A B C : Cat] (F : τ (Functor A B))
 : τ (@= (Functor (Functor_oplax_cat B C)
      (Functor_oplax_cat (Functor_oplax_cat I A) (Functor_oplax_cat I C)))
    (@comp_cat_fapp0 _ _ _ (nerve_oplax_postcomposition_func I A C) (@oplax_precomp_func A B C F))
    (@comp_cat_fapp0 _ _ _
      (@oplax_precomp_func (Functor_oplax_cat I A) (Functor_oplax_cat I B) (Functor_oplax_cat I C)
        (@nerve_oplax_postcomp_func I A B F))
      (nerve_oplax_postcomposition_func I B C)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_odd_comp_path _ _ _
      (@comp_cat_con_func (OddDual_cat A) (OddDual_cat B) (OddDual_cat C) (@OddDual_func A B F))
      (nerve_lax_postcomposition_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat C))))
    (@eq_trans _ _ _ _
      (@eq_ap
        (Functor (Functor_cat (OddDual_cat B) (OddDual_cat C))
          (Functor_cat (Functor_cat (OddDual_cat I) (OddDual_cat A)) (Functor_cat (OddDual_cat I) (OddDual_cat C))))
        (Functor (Functor_oplax_cat B C) (Functor_oplax_cat (Functor_oplax_cat I A) (Functor_oplax_cat I C)))
        (λ H, @OddDual_func _ _ H) _ _
        (@native_lax_postcomposition_source_path (OddDual_cat I) (OddDual_cat A) (OddDual_cat B) (OddDual_cat C)
          (@OddDual_func A B F)))
      (@nerve_odd_comp_path _ _ _
        (nerve_lax_postcomposition_func (OddDual_cat I) (OddDual_cat B) (OddDual_cat C))
        (@comp_cat_con_func (Functor_cat (OddDual_cat I) (OddDual_cat A))
          (Functor_cat (OddDual_cat I) (OddDual_cat B)) (Functor_cat (OddDual_cat I) (OddDual_cat C))
          (@comp_cat_cov_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat B) (@OddDual_func A B F)))));

symbol native_oplax_postcomposition_target_path [I A B C : Cat] (F : τ (Functor B C))
 : τ (@= (Functor (Functor_oplax_cat A B)
      (Functor_oplax_cat (Functor_oplax_cat I A) (Functor_oplax_cat I C)))
    (@comp_cat_fapp0 _ _ _
      (@nerve_oplax_postcomp_func (Functor_oplax_cat I A) (Functor_oplax_cat I B) (Functor_oplax_cat I C)
        (@nerve_oplax_postcomp_func I B C F))
      (nerve_oplax_postcomposition_func I A B))
    (@comp_cat_fapp0 _ _ _ (nerve_oplax_postcomposition_func I A C) (@nerve_oplax_postcomp_func A B C F)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_odd_comp_path _ _ _
      (nerve_lax_postcomposition_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat B))
      (@comp_cat_cov_func (Functor_cat (OddDual_cat I) (OddDual_cat A))
        (Functor_cat (OddDual_cat I) (OddDual_cat B)) (Functor_cat (OddDual_cat I) (OddDual_cat C))
        (@comp_cat_cov_func (OddDual_cat I) (OddDual_cat B) (OddDual_cat C) (@OddDual_func B C F)))))
    (@eq_trans _ _ _ _
      (@eq_ap
        (Functor (Functor_cat (OddDual_cat A) (OddDual_cat B))
          (Functor_cat (Functor_cat (OddDual_cat I) (OddDual_cat A)) (Functor_cat (OddDual_cat I) (OddDual_cat C))))
        (Functor (Functor_oplax_cat A B) (Functor_oplax_cat (Functor_oplax_cat I A) (Functor_oplax_cat I C)))
        (λ H, @OddDual_func _ _ H) _ _
        (@native_lax_postcomposition_target_path (OddDual_cat I) (OddDual_cat A) (OddDual_cat B) (OddDual_cat C)
          (@OddDual_func B C F)))
      (@nerve_odd_comp_path _ _ _
        (@comp_cat_cov_func (OddDual_cat A) (OddDual_cat B) (OddDual_cat C) (@OddDual_func B C F))
        (nerve_lax_postcomposition_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat C))));
