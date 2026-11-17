/*
  Native nerve construction and laws.
  Audited source: native_postcomposition_evaluation_core.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_postcomposition_parameter_core;
require open emdash.emdash3_2_native_postcomposition_laxity;

constant symbol native_lax_postcomposition_evaluation_path [I A C : Cat] (i : τ (Obj I))
 : τ (@= (Functor (Functor_cat A C) (Functor_cat (Functor_cat I A) C))
    (@comp_cat_fapp0 _ _ _
      (@comp_cat_cov_func (Functor_cat I A) (Functor_cat I C) C (@fapp0_func I C i))
      (nerve_lax_postcomposition_func I A C))
    (@comp_cat_con_func (Functor_cat I A) A C (@fapp0_func I A i)));
