/*
  Native nerve construction and laws.
  Audited source: native_join_cross_profile.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_walking_arrow_introduction;

symbol native_join_cone_cat (S : Cat) : Cat ≔ Join_cat Terminal_cat S;

symbol native_join_cross_base (S : Cat) : Cat ≔ Product_cat (Op_cat Terminal_cat) S;

symbol native_join_apex (S : Cat) : τ (Obj (native_join_cone_cat S))
≔ fapp0 (join_fst_func Terminal_cat S) Terminal_obj;

symbol native_join_hom_family (S : Cat) : τ (Catd (native_join_cross_base S))
≔ @Prof_reindex (native_join_cone_cat S) Terminal_cat (native_join_cone_cat S) S
    (Unit_prof (native_join_cone_cat S)) (join_fst_func Terminal_cat S) (join_snd_func Terminal_cat S);
