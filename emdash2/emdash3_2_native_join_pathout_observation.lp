/*
  Native nerve construction and laws.
  Audited source: native_join_pathout_observation.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_recursive_controls;
require open emdash.emdash3_2;

// Fix the left terminal coordinate while retaining the whole right branch.
symbol native_join_cross_parameter (S : Cat)
 : τ (Functor S (native_join_cross_base S))
≔ @Product_pair (Functor_cat S (Op_cat Terminal_cat)) (Functor_cat S S)
    (@Const_func S (Op_cat Terminal_cat) Terminal_obj) (@id_func S);

symbol native_join_path_family (S : Cat) : τ (Catd S)
≔ @hom_ (native_join_cone_cat S) S (join_snd_func Terminal_cat S) (native_join_apex S);

symbol native_join_path_section (S : Cat)
 : τ (Obj (@Pi_cat S (native_join_path_family S)))
≔ @section_pullback_sec S (native_join_cross_base S) (native_join_cross_parameter S)
    (native_join_hom_family S) (join_cross_transf Terminal_cat S);

// Totalize the section, then use its actual base change into PathOut.
symbol native_join_canonical_pathout (S : Cat)
 : τ (Functor S (@PathOut_cat (native_join_cone_cat S) (native_join_apex S)))
≔ @comp_cat_fapp0 S (@Sigma_cat S (native_join_path_family S))
    (@PathOut_cat (native_join_cone_cat S) (native_join_apex S))
    (@sigma_pullback_total_func S (native_join_cone_cat S) (join_snd_func Terminal_cat S)
      (@Rep_catd (native_join_cone_cat S) (native_join_apex S)))
    (@section_total_func S (native_join_path_family S) (native_join_path_section S));
