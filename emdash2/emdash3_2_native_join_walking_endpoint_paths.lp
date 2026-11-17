/*
  Native nerve construction and laws.
  Audited source: native_join_walking_endpoint_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_apex_after_step;
require open emdash.emdash3_2_native_terminal_join_right_core;
require open emdash.emdash3_2_native_simplex_face_endpoint_laws;

// Generic post/precomposition congruence: proof operations only.
symbol native_join_postcompose_comparison [K : Cat] [A B D : τ (Obj K)]
 (R : τ (Hom K B D)) [U V : τ (Hom K A B)]
 (p : τ (@= (Hom K A B) U V))
 : τ (@= (Hom K A D) (@comp_fapp0 K A B D R U) (@comp_fapp0 K A B D R V))
≔ @eq_ap (Hom K A B) (Hom K A D)
    (λ W : τ (Hom K A B), @comp_fapp0 K A B D R W) U V p;

symbol native_join_precompose_comparison [K : Cat] [A B D : τ (Obj K)]
 (R : τ (Hom K A B)) [U V : τ (Hom K B D)]
 (p : τ (@= (Hom K B D) U V))
 : τ (@= (Hom K A D) (@comp_fapp0 K A B D U R) (@comp_fapp0 K A B D V R))
≔ @eq_ap (Hom K B D) (Hom K A D)
    (λ W : τ (Hom K B D), @comp_fapp0 K A B D W R) U V p;

// Companion of the existing native_simplex_drop_from_vertex_path. The
// coefficient J stays neutral while the source unit view is applied.
symbol native_simplex_apex_from_vertex_path [J : τ (Obj NativeFaceCoefficient_cat)]
 (U : τ (Hom NativeFaceCoefficient_cat (@id_func Cat_cart) J))
 : τ (@= (Hom NativeFaceCoefficient_cat nerve_native_arrow_coeff (@id_func Cat_cart))
    (@comp_fapp0 NativeFaceCoefficient_cat nerve_native_arrow_coeff (native_simplex_step_coeff J)
      (@id_func Cat_cart) (native_simplex_apex_coeff J)
      (@native_simplex_step_transfor (@id_func Cat_cart) J U))
    nerve_native_arrow_source_coeff)
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_simplex_apex_coefficient_naturality (@id_func Cat_cart) J U))
    native_simplex_source_unit_path;

symbol native_join_walking_source_path
 : τ (@= (Hom NativeSimplexCoefficientCat nerve_native_arrow_coeff (native_oplax_diagram_coeff Terminal_cat))
    (@comp_fapp0 NativeSimplexCoefficientCat nerve_native_arrow_coeff
      (native_oplax_diagram_coeff WalkingArrow_cat) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat WalkingArrow_cat (@join_fst_func Terminal_cat Terminal_cat))
      native_join_walking_encoder_cart)
    (@comp_fapp0 NativeSimplexCoefficientCat nerve_native_arrow_coeff (@id_func Cat_cart)
      (native_oplax_diagram_coeff Terminal_cat) native_join_zero_encoder_cart nerve_native_arrow_source_coeff))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison NativeSimplexCoefficientCat nerve_native_arrow_coeff
      (native_oplax_diagram_coeff WalkingArrow_cat) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat WalkingArrow_cat (@join_fst_func Terminal_cat Terminal_cat))
      _ _ native_terminal_join_walking_unit)
    (@eq_trans _ _ _ _
      (@native_join_precompose_comparison NativeSimplexCoefficientCat nerve_native_arrow_coeff
        (native_simplex_step_coeff (native_oplax_diagram_coeff Terminal_cat)) (native_oplax_diagram_coeff Terminal_cat)
        (@native_simplex_step_transfor (@id_func Cat_cart) (native_oplax_diagram_coeff Terminal_cat)
          native_join_zero_encoder_cart)
        _ _ (native_terminal_join_left_coefficient_beta Terminal_cat))
      (@native_join_postcompose_comparison NativeSimplexCoefficientCat nerve_native_arrow_coeff
        (@id_func Cat_cart) (native_oplax_diagram_coeff Terminal_cat) native_join_zero_encoder_cart
        _ _ (@native_simplex_apex_from_vertex_path (native_oplax_diagram_coeff Terminal_cat)
          native_join_zero_encoder_cart)));

symbol native_join_walking_target_path
 : τ (@= (Hom NativeSimplexCoefficientCat nerve_native_arrow_coeff (native_oplax_diagram_coeff Terminal_cat))
    (@comp_fapp0 NativeSimplexCoefficientCat nerve_native_arrow_coeff
      (native_oplax_diagram_coeff WalkingArrow_cat) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat WalkingArrow_cat (@join_snd_func Terminal_cat Terminal_cat))
      native_join_walking_encoder_cart)
    (@comp_fapp0 NativeSimplexCoefficientCat nerve_native_arrow_coeff (@id_func Cat_cart)
      (native_oplax_diagram_coeff Terminal_cat) native_join_zero_encoder_cart nerve_native_arrow_target_coeff))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison NativeSimplexCoefficientCat nerve_native_arrow_coeff
      (native_oplax_diagram_coeff WalkingArrow_cat) (native_oplax_diagram_coeff Terminal_cat)
      (@native_oplax_shape_reindex Terminal_cat WalkingArrow_cat (@join_snd_func Terminal_cat Terminal_cat))
      _ _ native_terminal_join_walking_unit)
    (@eq_trans _ _ _ _
      (@native_join_precompose_comparison NativeSimplexCoefficientCat nerve_native_arrow_coeff
        (native_simplex_step_coeff (native_oplax_diagram_coeff Terminal_cat)) (native_oplax_diagram_coeff Terminal_cat)
        (@native_simplex_step_transfor (@id_func Cat_cart) (native_oplax_diagram_coeff Terminal_cat)
          native_join_zero_encoder_cart)
        _ _ (native_terminal_join_right_coefficient_beta Terminal_cat))
      (@eq_sym _ _ _ (@native_simplex_drop_from_vertex_path (native_oplax_diagram_coeff Terminal_cat)
        native_join_zero_encoder_cart)));
