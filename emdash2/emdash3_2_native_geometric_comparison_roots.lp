/*
  Native nerve construction and laws.
  Audited source: native_geometric_comparison_roots.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_whole_family;
require open emdash.emdash3_2;

injective symbol native_geometric_decode_cart (C : Cat)
 : τ (@StrictTransfor (Op_cat SemiCubePlus_cat) Cat_cart
    (geometric_semicubical_nerve_func C) (semicubical_nerve_func C));

symbol native_geometric_decode_transf (C : Cat)
 : τ (@Transf (Op_cat SemiCubePlus_cat) Cat_cart
    (geometric_semicubical_nerve_func C) (semicubical_nerve_func C))
≔ @strict_transfor _ _ _ _ (native_geometric_decode_cart C);

// Components are the original all-degree maps, including the terminal zero.
rule @tapp0_fapp0 _ _ _ _ $n
    (@strict_transfor _ _ _ _ (@native_geometric_decode_cart $C))
  ↪ nerve_geometric_cube_decode $C $n;

// Pre/right off-diagonal action follows the conventional whole action.
// The opposite boundary is independently derived below, not rewritten away.
rule @tapp1_func _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@native_geometric_decode_cart $C))
  ↪ @native_geometric_decode_family_right_hom $C $n $p;

// Companion at the capped projection order of fapp0(tapp1_func(...)).
// The no-companion control separately records that the whole rule alone
// does not normalize this route. No new semantic action is selected.
rule @tapp1_fapp0 _ _ _ _ $n $p
    (@strict_transfor _ _ _ _ (@native_geometric_decode_cart $C)) $f
  ↪ @comp_cat_fapp0 (nerve_geometric_cube_cat $C $n) (nerve_geometric_cube_cat $C $p) (CubicalLevel_cat $C $p)
      (nerve_geometric_cube_decode $C $p)
      (@geometric_semicubical_nerve_action $C $n $p $f);
