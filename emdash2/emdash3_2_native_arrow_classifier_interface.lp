/*
  Native nerve construction and laws.
  Audited source: native_arrow_classifier_interface.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_gray_transformation_graph;
require open emdash.emdash3_2_native_nerve_realization_review;
require open emdash.emdash3_2;

symbol nerve_default_lax_profile [A B : Cat]
  [F G : τ (Functor A B)] (epsilon : τ (@Transf A B F G))
  : τ (@IsLaxTransfor A B F G epsilon)
≔ λ Y : τ (Obj A), λ W : τ (Obj A), λ X : τ (Obj A),
  λ h : τ (Hom A W X),
  Struct_sigma
    (@eq_refl
      (Functor (Hom_cat A X Y)
        (Hom_cat B (@fapp0 A B F W) (@fapp0 A B G Y)))
      (@strict_transfor_pre_naturality_lhs_func A B F G epsilon Y W X h))
    (@eq_refl
      (Hom (Functor_cat (Hom_cat A X Y)
        (Hom_cat B (@fapp0 A B F W) (@fapp0 A B G Y)))
        (@strict_transfor_pre_naturality_lhs_func A B F G epsilon Y W X h)
        (@strict_transfor_pre_naturality_rhs_func A B F G epsilon Y W X h))
      (@strict_transfor_pre_naturality_transf A B F G epsilon Y W X h));

// The selected default graph uses the existing canonical lax admission.
symbol nerve_default_graph_func [B C : Cat] [F G : τ (Functor B C)]
  (eta : τ (@Transf B C F G)) : τ (Functor B (@LaxArrow_cat C))
≔ @gray_transf_graph_func B C F G
    (@make_lax_transfor B C F G eta (@nerve_default_lax_profile B C F G eta));

// Both heads are rigid. Source, target, total and original universal carrier
// stay explicit obligations; no arbitrary graph or nonidentity cell collapses.
unif_rule @gray_transf_graph_func $K $C $F $G $L
  ≡ @id Cat_cat $N
  ↪ [ $K ≡ @LaxArrow_cat $C; $N ≡ @LaxArrow_cat $C;
      $F ≡ @cubical_src_func $C; $G ≡ @cubical_tgt_func $C;
      @lax_transfor $K $C $F $G $L ≡ @nerve_native_universal_transf $C ];

// The selected generic classifier eta law now gives source generation.
// This is an interface guarantee, not a new derivation from the old basis.
symbol native_arrow_classifier_self_eta_path (C : Cat)
 : τ (@= (Functor (@LaxArrow_cat C) (@LaxArrow_cat C))
     (@nerve_default_graph_func (@LaxArrow_cat C) C
       (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C))
     (@id_func (@LaxArrow_cat C)))
≔ @eq_refl _ (@nerve_default_graph_func (@LaxArrow_cat C) C
       (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C));
