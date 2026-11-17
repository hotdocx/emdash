/*
  Native nerve construction and laws.
  Audited source: native_cube_inherited_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_outer_faces;
require open emdash.emdash3_2_native_geometric_all_inverse;
require open emdash.emdash3_2_omega_equiv_inverse_square;
require open emdash.emdash3_2_native_simplex_all_inverse;
require open emdash.emdash3_2_native_geometric_zero_inverse;
require open emdash.emdash3_2_native_cube_retraction;
require open emdash.emdash3_2_native_walking_cube_maps;
require open emdash.emdash3_2_native_tensor_coordinate_review;
require open emdash.emdash3_2_native_cube_reconstruction;
require open emdash.emdash3_2_native_arrow_classifier_interface;
require open emdash.emdash3_2_native_const_source_graph_prefix;

symbol native_walking_observer_naturality [A B : Cat]
 (F : τ (Functor A B)) (P : τ (@IsPseudoFunctor A B F))
 : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat A) (LaxArrow_cat B))
    (@comp_cat_fapp0 _ _ _ (@CubicalArrow_func A B F P) (nerve_walking_observe_func A))
    (@comp_cat_fapp0 _ _ _ (nerve_walking_observe_func B)
      (@nerve_oplax_postcomp_func WalkingArrow_cat A B F)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (LaxArrow_cat A) (LaxArrow_cat B))
      (Functor (Functor_oplax_cat WalkingArrow_cat A) (LaxArrow_cat B))
      (λ H, @comp_cat_fapp0 _ _ _ H (nerve_walking_observe_func A))
      _ _ (@native_arrow_capability_path A B F P (@nerve_default_functor_pseudo A B F)))
    (@eq_trans _ _ _ _
      (@native_coefficient_naturality_path Cat_cart Cat_cart
        (native_oplax_diagram_coeff WalkingArrow_cat) nerve_native_arrow_coeff
        native_join_walking_observer_cart A B F)
      (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat A) (Functor_oplax_cat WalkingArrow_cat B))
        (Functor (Functor_oplax_cat WalkingArrow_cat A) (LaxArrow_cat B))
        (λ H, @comp_cat_fapp0 _ _ _ (nerve_walking_observe_func B) H)
        _ _ (@native_oplax_coeff_map_path WalkingArrow_cat A B F)));

// The recursive square uses the caller's existing capability, not a new one.
// Its equality argument is proof data only; no operational map accepts it.
symbol native_walking_lift_square_path [X Y A B : Cat]
 (d : τ (Functor X A)) (e : τ (Functor Y B))
 (F : τ (Functor A B)) (P : τ (@IsPseudoFunctor A B F))
 (h : τ (Functor X Y))
 (p : τ (@= (Functor X B) (@comp_cat_fapp0 _ _ _ F d) (@comp_cat_fapp0 _ _ _ e h)))
 : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat X) (LaxArrow_cat B))
    (@comp_cat_fapp0 _ _ _ (@CubicalArrow_func A B F P)
      (@comp_cat_fapp0 _ _ _ (nerve_walking_observe_func A)
        (@nerve_oplax_postcomp_func WalkingArrow_cat X A d)))
    (@comp_cat_fapp0 _ _ _
      (@comp_cat_fapp0 _ _ _ (nerve_walking_observe_func B)
        (@nerve_oplax_postcomp_func WalkingArrow_cat Y B e))
      (@nerve_oplax_postcomp_func WalkingArrow_cat X Y h)))
≔ @eq_trans _ _ _ _
    (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat A) (LaxArrow_cat B))
      (Functor (Functor_oplax_cat WalkingArrow_cat X) (LaxArrow_cat B))
      (λ H, @comp_cat_fapp0 _ _ _ H (@nerve_oplax_postcomp_func WalkingArrow_cat X A d))
      _ _ (@native_walking_observer_naturality A B F P))
    (@eq_ap (Functor (Functor_oplax_cat WalkingArrow_cat X) (Functor_oplax_cat WalkingArrow_cat B))
      (Functor (Functor_oplax_cat WalkingArrow_cat X) (LaxArrow_cat B))
      (λ H, @comp_cat_fapp0 _ _ _ (nerve_walking_observe_func B) H)
      _ _ (@eq_trans _ _ _ _
        (@nerve_oplax_postcomp_comp_path WalkingArrow_cat X A B d F)
        (@eq_trans _ _ _ _
          (@eq_ap (Functor X B)
            (Functor (Functor_oplax_cat WalkingArrow_cat X) (Functor_oplax_cat WalkingArrow_cat B))
            (λ K, @nerve_oplax_postcomp_func WalkingArrow_cat X B K) _ _ p)
          (@eq_sym _ _ _ (@nerve_oplax_postcomp_comp_path WalkingArrow_cat X Y B h e)))));
