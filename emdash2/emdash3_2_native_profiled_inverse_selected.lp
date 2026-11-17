/*
  Native nerve construction and laws.
  Audited source: native_profiled_inverse_selected.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_index_hom_comparison;
require open emdash.emdash3_2_native_discrete_source_functor_eta;
require open emdash.emdash3_2;
require open emdash.emdash3_2_native_geometric_whole_family;
require open emdash.emdash3_2_native_geometric_comparison_roots;
require open emdash.emdash3_2_native_profiled_inverse_core;

// Reuse the actual original inverse maps and laws in the admitted coefficient.
symbol native_geometric_pointwise_inverse_data (C : Cat)
 : τ (@StrictTransfPointwiseOmegaAlong (Op_cat SemiCubePlus_cat) Cat_cart
    (geometric_semicubical_nerve_func C) (semicubical_nerve_func C)
    (native_geometric_decode_transf C))
≔ λ n : τ Nat_grpd,
    @omega_equiv_along_intro Cat_cart
      (nerve_geometric_cube_cat C n) (CubicalLevel_cat C n)
      (nerve_geometric_cube_decode C n)
      (nerve_geometric_cube_encode C n) (nerve_geometric_cube_encode C n)
      (sigma_Fst (nerve_geometric_cube_laws C n))
      (sigma_Snd (nerve_geometric_cube_laws C n));

symbol native_geometric_inverse_left (C : Cat)
 : τ (@Transf (Op_cat SemiCubePlus_cat) Cat_cart
    (semicubical_nerve_func C) (geometric_semicubical_nerve_func C))
≔ @native_profiled_inverse_left (Op_cat SemiCubePlus_cat) Cat_cart
    (geometric_semicubical_nerve_func C) (semicubical_nerve_func C)
    (native_geometric_decode_cart C) (native_geometric_pointwise_inverse_data C);
