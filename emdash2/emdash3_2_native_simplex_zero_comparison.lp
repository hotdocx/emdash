/*
  Native nerve construction and laws.
  Audited source: native_simplex_zero_comparison.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_terminal_join_universality;
require open emdash.emdash3_2_native_geometric_zero_inverse;

// Stage the whole fixed-shape evaluation before substituting the constant
// diagram constructor. This uses the existing represented/raw comparison.
symbol native_oplax_shape_point_path [K S C : Cat]
 (D : τ (Functor K (Functor_oplax_cat S C))) (s : τ (Obj S))
 : τ (@= (Functor K C)
    (@fapp0 S (Functor_cat K C) (@diagram_oplax_family_shape_func K S C D) s)
    (@comp_cat_fapp0 K (Functor_oplax_cat S C) C (@diagram_oplax_evaluation_at_func S C s) D))
≔ @eq_refl _ _;

symbol native_simplex_zero_decode_encode (C : Cat)
 : τ (@= (Functor C C)
    (@comp_cat_fapp0 _ _ _ (nerve_geometric_zero_decode C)
      (native_constant_diagram_exchange Terminal_cat C)) (@id_func C))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_oplax_shape_point_path C Terminal_cat C
      (native_constant_diagram_exchange Terminal_cat C) Terminal_obj))
    (@eq_ap (Functor Terminal_cat (Functor_cat C C)) (Functor C C)
      (λ H, @fapp0 Terminal_cat (Functor_cat C C) H Terminal_obj)
      _ _ (@native_constant_diagram_exchange_path C Terminal_cat C (@id_func C)));

// The two existing constant encoders agree by their shared whole decoder.
symbol native_simplex_zero_encoder_path (C : Cat)
 : τ (@= (Functor C (nerve_geometric_zero_cat C))
    (native_constant_diagram_exchange Terminal_cat C) (nerve_geometric_zero_encode C))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _
      (@eq_ap (Functor (nerve_geometric_zero_cat C) (nerve_geometric_zero_cat C))
        (Functor C (nerve_geometric_zero_cat C))
        (λ H, @comp_cat_fapp0 _ _ _ H (native_constant_diagram_exchange Terminal_cat C))
        _ _ (nerve_geometric_zero_encode_decode C)))
    (@eq_ap (Functor C C) (Functor C (nerve_geometric_zero_cat C))
      (λ H, @comp_cat_fapp0 _ _ _ (nerve_geometric_zero_encode C) H)
      _ _ (native_simplex_zero_decode_encode C));

symbol native_simplex_zero_encode_decode (C : Cat)
 : τ (@= (Functor (nerve_geometric_zero_cat C) (nerve_geometric_zero_cat C))
    (@comp_cat_fapp0 _ _ _ (native_constant_diagram_exchange Terminal_cat C)
      (nerve_geometric_zero_decode C)) (@id_func (nerve_geometric_zero_cat C)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor C (nerve_geometric_zero_cat C))
      (Functor (nerve_geometric_zero_cat C) (nerve_geometric_zero_cat C))
      (λ H, @comp_cat_fapp0 _ _ _ H (nerve_geometric_zero_decode C))
      _ _ (native_simplex_zero_encoder_path C))
    (nerve_geometric_zero_encode_decode C);
