/*
  Native nerve construction and laws.
  Audited source: native_tensor_profile_laws.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_geometric_face_words;
require open emdash.emdash3_2_native_cube_word_reversal_coherence;
require open emdash.emdash3_2_native_profile_restore;

symbol native_profile_forget_admit_path (A B : Cat)
 : τ (@= (Functor (Functor_cat A B) (Functor_cat A B))
    (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func A B) (nerve_lax_profile_admit_func A B))
    (@id_func (Functor_cat A B)))
≔ @eq_refl _ _;

// A proof-only middle cancellation, preserving both arbitrary outside maps.
symbol native_profile_cancel_middle [K L A B : Cat]
 (F : τ (Functor K (Functor_cat A B))) (G : τ (Functor (Functor_cat A B) L))
 : τ (@= (Functor K L)
    (@comp_cat_fapp0 _ _ _ G
      (@comp_cat_fapp0 _ _ _ (@grayhom_lax_include_func A B)
        (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func A B) F)))
    (@comp_cat_fapp0 _ _ _ G F))
≔ @eq_ap (Functor (Functor_cat A B) (Functor_cat A B)) (Functor K L)
    (λ H : τ (Functor (Functor_cat A B) (Functor_cat A B)),
      @comp_cat_fapp0 K (Functor_cat A B) L G
        (@comp_cat_fapp0 K (Functor_cat A B) (Functor_cat A B) H F))
    _ _ (native_profile_forget_admit_path A B);

symbol native_ordinary_precompose_comp [A B D C : Cat]
 (F : τ (Functor A B)) (G : τ (Functor B D))
 : τ (@= (Functor (Functor_cat D C) (Functor_cat A C))
    (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) (@comp_cat_con_func B D C G))
    (@comp_cat_con_func A D C (@comp_cat_fapp0 _ _ _ G F)))
≔ @eq_refl _ _;

// The same ordinary law with both surrounding maps retained explicitly.
symbol native_ordinary_precompose_context_path [A B D C K L : Cat]
 (F : τ (Functor A B)) (G : τ (Functor B D))
 (U : τ (Functor (Functor_cat A C) L)) (V : τ (Functor K (Functor_cat D C)))
 : τ (@= (Functor K L)
    (@comp_cat_fapp0 _ _ _ U
      (@comp_cat_fapp0 _ _ _ (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) (@comp_cat_con_func B D C G)) V))
    (@comp_cat_fapp0 _ _ _ U (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A D C (@comp_cat_fapp0 _ _ _ G F)) V)))
≔ @eq_ap (Functor (Functor_cat D C) (Functor_cat A C)) (Functor K L)
    (λ H : τ (Functor (Functor_cat D C) (Functor_cat A C)),
      @comp_cat_fapp0 K (Functor_cat A C) L U (@comp_cat_fapp0 K (Functor_cat D C) (Functor_cat A C) H V))
    (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) (@comp_cat_con_func B D C G))
    (@comp_cat_con_func A D C (@comp_cat_fapp0 _ _ _ G F))
    (@native_ordinary_precompose_comp A B D C F G);

// Keep the transitivity middle explicit: canonical profile cancellation and
// ordinary precomposition coherence are separate proof steps.
symbol native_profile_precompose_comp [A B D C : Cat]
 (F : τ (Functor A B)) (G : τ (Functor B D))
 : τ (@= (Functor (GrayHom_lax D C) (GrayHom_lax A C))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose A B C F) (@nerve_profile_precompose B D C G))
    (@nerve_profile_precompose A D C (@comp_cat_fapp0 _ _ _ G F)))
≔ @eq_trans (Functor (GrayHom_lax D C) (GrayHom_lax A C))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose A B C F) (@nerve_profile_precompose B D C G))
    (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func A C)
      (@comp_cat_fapp0 _ _ _
        (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func A B C F) (@comp_cat_con_func B D C G))
        (@grayhom_lax_include_func D C)))
    (@nerve_profile_precompose A D C (@comp_cat_fapp0 _ _ _ G F))
    (@native_profile_cancel_middle (GrayHom_lax D C) (GrayHom_lax A C) B C
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D C G) (@grayhom_lax_include_func D C))
      (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func A C) (@comp_cat_con_func A B C F)))
    (@native_ordinary_precompose_context_path A B D C (GrayHom_lax D C) (GrayHom_lax A C)
      F G (nerve_lax_profile_admit_func A C) (@grayhom_lax_include_func D C));

// Ordinary fixed pre/postcomposition commute by the two existing whole Hom
// factorizations. This is not unrestricted interchange of two lax transfors.
symbol nerve_fixed_prepost_path [B D C E : Cat]
  (F : τ (Functor B D)) (H : τ (Functor C E))
  : τ (@= (Functor (Functor_cat D C) (Functor_cat B E))
      (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C E H) (@comp_cat_con_func B D C F))
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D E F) (@comp_cat_cov_func D C E H)))
≔ @eq_trans (Functor (Functor_cat D C) (Functor_cat B E))
    (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C E H) (@comp_cat_con_func B D C F))
    (@Hom_func Cat_cat D B C E F H)
    (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D E F) (@comp_cat_cov_func D C E H))
    (@eq_refl _ (@Hom_func Cat_cat D B C E F H))
    (@eq_refl _ (@Hom_func Cat_cat D B C E F H));

symbol native_profile_prepost [B D C E : Cat]
 (F : τ (Functor B D)) (H : τ (Functor C E))
 : τ (@= (Functor (GrayHom_lax D C) (GrayHom_lax B E))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_postcompose B C E H) (@nerve_profile_precompose B D C F))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D E F) (@nerve_profile_postcompose D C E H)))
≔ @eq_trans (Functor (GrayHom_lax D C) (GrayHom_lax B E))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_postcompose B C E H) (@nerve_profile_precompose B D C F))
    (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B E)
      (@comp_cat_fapp0 _ _ _
        (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C E H) (@comp_cat_con_func B D C F))
        (@grayhom_lax_include_func D C)))
    (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D E F) (@nerve_profile_postcompose D C E H))
    (@native_profile_cancel_middle (GrayHom_lax D C) (GrayHom_lax B E) B C
      (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D C F) (@grayhom_lax_include_func D C))
      (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B E) (@comp_cat_cov_func B C E H)))
    (@eq_trans (Functor (GrayHom_lax D C) (GrayHom_lax B E))
      (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B E)
        (@comp_cat_fapp0 _ _ _
          (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C E H) (@comp_cat_con_func B D C F))
          (@grayhom_lax_include_func D C)))
      (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B E)
        (@comp_cat_fapp0 _ _ _
          (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D E F) (@comp_cat_cov_func D C E H))
          (@grayhom_lax_include_func D C)))
      (@comp_cat_fapp0 _ _ _ (@nerve_profile_precompose B D E F) (@nerve_profile_postcompose D C E H))
      (@eq_ap (Functor (Functor_cat D C) (Functor_cat B E))
        (Functor (GrayHom_lax D C) (GrayHom_lax B E))
        (λ K : τ (Functor (Functor_cat D C) (Functor_cat B E)),
          @comp_cat_fapp0 (GrayHom_lax D C) (Functor_cat B E) (GrayHom_lax B E)
            (nerve_lax_profile_admit_func B E)
            (@comp_cat_fapp0 (GrayHom_lax D C) (Functor_cat D C) (Functor_cat B E)
              K (@grayhom_lax_include_func D C)))
        (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func B C E H) (@comp_cat_con_func B D C F))
        (@comp_cat_fapp0 _ _ _ (@comp_cat_con_func B D E F) (@comp_cat_cov_func D C E H))
        (@nerve_fixed_prepost_path B D C E F H))
      (@eq_sym _ _ _
        (@native_profile_cancel_middle (GrayHom_lax D C) (GrayHom_lax B E) D E
          (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func D C E H) (@grayhom_lax_include_func D C))
          (@comp_cat_fapp0 _ _ _ (nerve_lax_profile_admit_func B E) (@comp_cat_con_func B D E F)))));
