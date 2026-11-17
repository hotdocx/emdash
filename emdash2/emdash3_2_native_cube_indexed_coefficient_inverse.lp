/*
  Native nerve construction and laws.
  Audited source: native_cube_indexed_coefficient_inverse.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_indexed_decoder_coefficient_root;
require open emdash.emdash3_2_omega_equiv_composition;

symbol native_cube_indexed_decoder_coefficient_inverse_data
 : τ (@StrictTransfPointwiseOmegaAlong Cat_cart NativeCubeNerveCartesianFamily_cat
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func native_cube_indexed_decoder_coefficient_transf)
≔ λ C : Cat,
    @pointwise_cart_omega_along (Op_cat SemiCubePlus_cat) Cat_cart
      (geometric_semicubical_nerve_func C) (semicubical_nerve_func C)
      (native_geometric_decode_cart C) (native_geometric_pointwise_inverse_data C);

symbol native_cube_indexed_encoder_coefficient_transf
 : τ (@Transf Cat_cart NativeCubeNerveCartesianFamily_cat
    native_cube_nerve_coefficient_func geometric_cube_nerve_coefficient_func)
≔ @native_profiled_inverse_left Cat_cart NativeCubeNerveCartesianFamily_cat
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func
    native_cube_indexed_decoder_coefficient_cart native_cube_indexed_decoder_coefficient_inverse_data;

symbol native_cube_indexed_encoder_coefficient_right
 : τ (@Transf Cat_cart NativeCubeNerveCartesianFamily_cat
    native_cube_nerve_coefficient_func geometric_cube_nerve_coefficient_func)
≔ @native_profiled_inverse_right Cat_cart NativeCubeNerveCartesianFamily_cat
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func
    native_cube_indexed_decoder_coefficient_cart native_cube_indexed_decoder_coefficient_inverse_data;

symbol native_cube_indexed_coefficient_comparison_equivalence
 : τ (@OmegaEquivAlong (Functor_cat Cat_cart NativeCubeNerveCartesianFamily_cat)
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func native_cube_indexed_decoder_coefficient_transf)
≔ @omega_equiv_along_intro (Functor_cat Cat_cart NativeCubeNerveCartesianFamily_cat)
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func native_cube_indexed_decoder_coefficient_transf
    native_cube_indexed_encoder_coefficient_transf native_cube_indexed_encoder_coefficient_right
    (@native_profiled_inverse_left_law Cat_cart NativeCubeNerveCartesianFamily_cat
      geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func
      native_cube_indexed_decoder_coefficient_cart native_cube_indexed_decoder_coefficient_inverse_data)
    (@native_profiled_inverse_right_law Cat_cart NativeCubeNerveCartesianFamily_cat
      geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func
      native_cube_indexed_decoder_coefficient_cart native_cube_indexed_decoder_coefficient_inverse_data);

symbol native_cube_indexed_coefficient_comparison_iso
 : τ (IsoEvidence (Functor_cat Cat_cart NativeCubeNerveCartesianFamily_cat)
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func)
≔ @omega_equiv_along_iso_evidence (Functor_cat Cat_cart NativeCubeNerveCartesianFamily_cat)
    geometric_cube_nerve_coefficient_func native_cube_nerve_coefficient_func
    native_cube_indexed_decoder_coefficient_transf native_cube_indexed_coefficient_comparison_equivalence;

symbol native_cube_indexed_encoder_coefficient_component_path (C : Cat)
 : τ (@= (@Transf (Op_cat SemiCubePlus_cat) Cat_cart
      (semicubical_nerve_func C) (geometric_semicubical_nerve_func C))
    (@strict_transfor _ _ _ _
      (@tapp0_fapp0 Cat_cart NativeCubeNerveCartesianFamily_cat _ _ C native_cube_indexed_encoder_coefficient_transf))
    (native_geometric_inverse_left C))
≔ @make_strict_transfor_carrier_path (Op_cat SemiCubePlus_cat) Cat_cart
    (semicubical_nerve_func C) (geometric_semicubical_nerve_func C)
    (native_geometric_inverse_left C)
    (@strict_inverse_is_strict (Op_cat SemiCubePlus_cat) Cat_cart
      (geometric_semicubical_nerve_func C) (semicubical_nerve_func C)
      (native_geometric_decode_cart C) (native_geometric_pointwise_inverse_data C));
