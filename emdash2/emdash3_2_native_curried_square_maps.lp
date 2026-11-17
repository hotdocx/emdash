/*
  Native nerve construction and laws.
  Audited source: native_curried_square_maps.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_nerve_graph_whole_review;
require open emdash.emdash3_2_cubical_levels;

symbol nerve_oplax_postcomp_func [I A B : Cat] (F : τ (Functor A B))
  : τ (Functor (Functor_oplax_cat I A) (Functor_oplax_cat I B))
≔ @OddDual_func
    (Functor_cat (OddDual_cat I) (OddDual_cat A))
    (Functor_cat (OddDual_cat I) (OddDual_cat B))
    (@comp_cat_cov_func (OddDual_cat I) (OddDual_cat A) (OddDual_cat B)
      (@OddDual_func A B F));
