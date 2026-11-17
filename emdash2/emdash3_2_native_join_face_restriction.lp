/*
  Native nerve construction and laws.
  Audited source: native_join_face_restriction.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_reverse_readback;

symbol native_oplax_shape_component_whole_path [S P C : Cat]
 (j : τ (Functor S P))
 : τ (@= (Functor (Functor_oplax_cat P C) (Functor_oplax_cat S C))
    (@native_oplax_shape_component S P j C) (@oplax_precomp_func S P C j))
≔ @eq_refl _ _;
