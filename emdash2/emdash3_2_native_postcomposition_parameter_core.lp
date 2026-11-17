/*
  Native nerve construction and laws.
  Audited source: native_postcomposition_parameter_core.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_postcomposition_owner;

// Fixed source reindexing, retaining the original F and every category.
constant symbol native_lax_postcomposition_source_path [I A B C : Cat]
 (F : τ (Functor A B))
 : τ (@= (Functor (Functor_cat B C) (Functor_cat (Functor_cat I A) (Functor_cat I C)))
    (@comp_cat_fapp0 _ _ _ (nerve_lax_postcomposition_func I A C) (@comp_cat_con_func A B C F))
    (@comp_cat_fapp0 _ _ _
      (@comp_cat_con_func (Functor_cat I A) (Functor_cat I B) (Functor_cat I C) (@comp_cat_cov_func I A B F))
      (nerve_lax_postcomposition_func I B C)));

// Fixed coefficient postcomposition, with general lax parameter transfors.
constant symbol native_lax_postcomposition_target_path [I A B C : Cat]
 (F : τ (Functor B C))
 : τ (@= (Functor (Functor_cat A B) (Functor_cat (Functor_cat I A) (Functor_cat I C)))
    (@comp_cat_fapp0 _ _ _
      (@comp_cat_cov_func (Functor_cat I A) (Functor_cat I B) (Functor_cat I C) (@comp_cat_cov_func I B C F))
      (nerve_lax_postcomposition_func I A B))
    (@comp_cat_fapp0 _ _ _ (nerve_lax_postcomposition_func I A C) (@comp_cat_cov_func A B C F)));
