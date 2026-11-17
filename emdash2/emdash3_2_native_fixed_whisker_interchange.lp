/*
  Native nerve construction and laws.
  Audited source: native_fixed_whisker_interchange.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_strict_functor_actions;

symbol native_Hom_post_view [C : Cat] [x y z : τ (Obj C)] (f : τ (Hom C y z))
  : τ (@= (Functor (Hom_cat C x y) (Hom_cat C x z))
      (@Hom_func C x x y z (@id C x) f)
      (@hom_postcomp_func C C (@id_func C) x y z f))
≔ @eq_refl _ _;

symbol native_Hom_pre_view [C : Cat] [x y z : τ (Obj C)] (g : τ (Hom C x y))
  : τ (@= (Functor (Hom_cat C y z) (Hom_cat C x z))
      (@Hom_func C y x z z g (@id C z))
      (@hom_precomp_along_func C C (@id_func C) z x y g))
≔ @eq_refl _ _;

symbol native_Hom_post_pre_path [C : Cat] [x a y b : τ (Obj C)]
  (g : τ (Hom C a x)) (f : τ (Hom C y b))
  : τ (@= (Functor (Hom_cat C x y) (Hom_cat C a b))
      (@Hom_func C x a y b g f)
      (@comp_cat_fapp0 (Hom_cat C x y) (Hom_cat C a y) (Hom_cat C a b)
        (@hom_postcomp_func C C (@id_func C) a y b f)
        (@hom_precomp_along_func C C (@id_func C) y a x g)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (Hom_cat C a y) (Hom_cat C a b))
      (Functor (Hom_cat C x y) (Hom_cat C a b))
      (λ H, @comp_cat_fapp0 _ _ _ H (@Hom_func C x a y y g (@id C y)))
      _ _ (@native_Hom_post_view C a y b f))
    (@eq_ap (Functor (Hom_cat C x y) (Hom_cat C a y))
      (Functor (Hom_cat C x y) (Hom_cat C a b))
      (λ H, @comp_cat_fapp0 _ _ _ (@hom_postcomp_func C C (@id_func C) a y b f) H)
      _ _ (@native_Hom_pre_view C a x y g));

symbol native_Hom_pre_post_path [C : Cat] [x a y b : τ (Obj C)]
  (g : τ (Hom C a x)) (f : τ (Hom C y b))
  : τ (@= (Functor (Hom_cat C x y) (Hom_cat C a b))
      (@Hom_func C x a y b g f)
      (@comp_cat_fapp0 (Hom_cat C x y) (Hom_cat C x b) (Hom_cat C a b)
        (@hom_precomp_along_func C C (@id_func C) b a x g)
        (@hom_postcomp_func C C (@id_func C) x y b f)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (Hom_cat C x b) (Hom_cat C a b))
      (Functor (Hom_cat C x y) (Hom_cat C a b))
      (λ H, @comp_cat_fapp0 _ _ _ H (@Hom_func C x x y b (@id C x) f))
      _ _ (@native_Hom_pre_view C a x b g))
    (@eq_ap (Functor (Hom_cat C x y) (Hom_cat C x b))
      (Functor (Hom_cat C x y) (Hom_cat C a b))
      (λ H, @comp_cat_fapp0 _ _ _ (@hom_precomp_along_func C C (@id_func C) b a x g) H)
      _ _ (@native_Hom_post_view C x y b f));

symbol native_fixed_whisker_interchange_path [K X A B : Cat]
  (D : τ (Functor K X)) (F : τ (Functor A B))
  : τ (@= (Functor (Functor_cat X A) (Functor_cat K B))
      (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func K A B F) (@comp_cat_con_func K X A D))
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func K X B D) (@comp_cat_cov_func X A B F)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_Hom_post_pre_path Cat_cat X K A B D F))
    (@native_Hom_pre_post_path Cat_cat X K A B D F);
