/*
  Native nerve construction and laws.
  Audited source: native_cube_evaluation_views.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2;

symbol native_evaluation_postcompose_path [I A B : Cat]
 (i : τ (Obj I)) (F : τ (Functor A B))
 : τ (@= (Functor (Functor_cat I A) B)
    (@comp_cat_fapp0 _ _ _ (@fapp0_func I B i) (@comp_cat_cov_func I A B F))
    (@comp_cat_fapp0 _ _ _ F (@fapp0_func I A i)))
≔ @eq_refl _ _;

symbol native_evaluation_precompose_path [I J C : Cat]
 (i : τ (Obj I)) (F : τ (Functor I J))
 : τ (@= (Functor (Functor_cat J C) C)
    (@comp_cat_fapp0 _ _ _ (@fapp0_func I C i) (@comp_cat_con_func I J C F))
    (@fapp0_func J C (fapp0 F i)))
≔ @eq_refl _ _;
