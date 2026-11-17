/*
  Native nerve construction and laws.
  Audited source: native_biclosed_interface.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_generic_left_maps;
require open emdash.emdash3_2_iso_evidence_constructors;

constant symbol nerve_left_uncurry_curry_path (I B C : Cat)
 : τ (@= (Functor (Functor_oplax_cat (GrayTensor_R I B) C)
       (Functor_oplax_cat (GrayTensor_R I B) C))
    (@comp_cat_fapp0 _ _ _ (nerve_left_uncurry_func I B C) (nerve_left_curry_func I B C))
    (@id_func (Functor_oplax_cat (GrayTensor_R I B) C)));

constant symbol nerve_left_curry_uncurry_path (I B C : Cat)
 : τ (@= (Functor (Functor_oplax_cat B (Functor_oplax_cat I C))
       (Functor_oplax_cat B (Functor_oplax_cat I C)))
    (@comp_cat_fapp0 _ _ _ (nerve_left_curry_func I B C) (nerve_left_uncurry_func I B C))
    (@id_func (Functor_oplax_cat B (Functor_oplax_cat I C))));

symbol nerve_left_closure_iso (I B C : Cat)
 : τ (IsoEvidence Cat_cat (Functor_oplax_cat (GrayTensor_R I B) C)
       (Functor_oplax_cat B (Functor_oplax_cat I C)))
≔ @iso_evidence_intro Cat_cat (Functor_oplax_cat (GrayTensor_R I B) C)
    (Functor_oplax_cat B (Functor_oplax_cat I C))
    (nerve_left_curry_func I B C) (nerve_left_uncurry_func I B C)
    (nerve_left_uncurry_curry_path I B C) (nerve_left_curry_uncurry_path I B C);
