/*
  Native nerve construction and laws.
  Audited source: native_exchange_target_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_evaluation_target_naturality;

symbol native_exchange_target_raw_path [K S A B : Cat]
  (D : τ (Functor K (Functor_oplax_cat S A))) (F : τ (Functor A B))
  : τ (@= (Functor S (Functor_cat K B))
      (@comp_cat_fapp0 S (Functor_cat K A) (Functor_cat K B)
        (@comp_cat_cov_func K A B F) (@diagram_oplax_family_shape_func K S A D))
      (@diagram_oplax_family_shape_func K S B
        (@comp_cat_fapp0 K (Functor_oplax_cat S A) (Functor_oplax_cat S B)
          (@native_oplax_postcomp_func S A B F) D)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (Functor_cat (Functor_oplax_cat S A) A) (Functor_cat K B))
      (Functor S (Functor_cat K B))
      (λ H, @comp_cat_fapp0 _ _ _ H (@diagram_oplax_evaluation_func S A))
      _ _ (@native_fixed_whisker_interchange_path K (Functor_oplax_cat S A) A B D F))
    (@eq_ap (Functor S (Functor_cat (Functor_oplax_cat S A) B))
      (Functor S (Functor_cat K B))
      (λ H, @comp_cat_fapp0 _ _ _ (@comp_cat_con_func K (Functor_oplax_cat S A) B D) H)
      _ _ (@native_oplax_evaluation_target_path S A B F));
