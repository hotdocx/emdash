/*
  Native nerve construction and laws.
  Audited source: native_nerve_graph_whole_review.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_arrow_classifier_interface;
require open emdash.emdash3_2_native_const_source_graph_prefix;
require open emdash.emdash3_2_native_walking_observer_prefix;
require open emdash.emdash3_2_native_structural_walking_realization;
require open emdash.emdash3_2_native_nerve_generation_review;

// Typed identity view of the existing fixed-precomposition boundary.
// Generic H,F,G remain visible while the two ordinary presentations are
// compared. There is no equality argument or new normalization clause.
protected symbol nerve_prewhisker_transf_view [A B C : Cat]
  (H : τ (Functor A B)) [F G : τ (Functor B C)]
  (eta : τ (@Transf A C
    (@hom_precomp_along_fapp0 Cat_cat Cat_cat (@id_func Cat_cat) C A B H F)
    (@hom_precomp_along_fapp0 Cat_cat Cat_cat (@id_func Cat_cat) C A B H G)))
  : τ (@Transf A C (@comp_cat_fapp0 A B C F H) (@comp_cat_fapp0 A B C G H))
≔ eta;

symbol nerve_graph_universal_cell [B C : Cat] [F G : τ (Functor B C)]
  (L : τ (@LaxTransfor B C F G)) : τ (@Transf B C F G)
≔ @nerve_prewhisker_transf_view B (@LaxArrow_cat C) C
    (@gray_transf_graph_func B C F G L) (@cubical_src_func C) (@cubical_tgt_func C)
    (@hom_precomp_along_fapp1_fapp0 Cat_cat Cat_cat (@id_func Cat_cat)
      C B (@LaxArrow_cat C) (@gray_transf_graph_func B C F G L)
      (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C));

// Whole projection of the existing graph through the native universal cell.
// Fixed prewhiskering is the ordinary mapping action, not Cartesian joint
// composition of two arbitrary lax transformations.
unif_rule
  @hom_precomp_along_fapp1_fapp0 Cat_cat Cat_cat (@id Cat_cat Cat_cat)
    _ _ _ (@gray_transf_graph_func $B $C $F $G $L) _ _
    (@nerve_native_universal_transf $C)
  ≡ $observed ↪ [ @lax_transfor $B $C $F $G $L ≡ $observed ];

symbol nerve_graph_universal_path [B C : Cat] [F G : τ (Functor B C)]
  (L : τ (@LaxTransfor B C F G))
  : τ (@= (@Transf B C F G)
      (@nerve_graph_universal_cell B C F G L) (@lax_transfor B C F G L))
≔ @eq_refl (@Transf B C F G) (@nerve_graph_universal_cell B C F G L);

// General opposite-profile reindexing uses only the existing fixed
// prewhiskering action. Keep both original D and F in the whole term.
symbol nerve_oplax_reindex_generator_path [A B I C : Cat]
  (D : τ (Functor B (Functor_oplax_cat I C))) (F : τ (Functor A B))
  [i j : τ (Obj I)] (u : τ (Hom I i j))
  : τ (@= (@Transf A C
      (@comp_cat_fapp0 A B C (@diagram_oplax_family_at_func B I C D i) F)
      (@comp_cat_fapp0 A B C (@diagram_oplax_family_at_func B I C D j) F))
      (@diagram_oplax_family_transf A I C
        (@comp_cat_fapp0 A B (Functor_oplax_cat I C) D F) i j u)
      (@hom_precomp_along_fapp1_fapp0 Cat_cat Cat_cat (@id_func Cat_cat)
        C A B F (@diagram_oplax_family_at_func B I C D i)
        (@diagram_oplax_family_at_func B I C D j)
        (@diagram_oplax_family_transf B I C D i j u)))
≔ @eq_refl (@Transf A C
    (@comp_cat_fapp0 A B C (@diagram_oplax_family_at_func B I C D i) F)
    (@comp_cat_fapp0 A B C (@diagram_oplax_family_at_func B I C D j) F))
    (@diagram_oplax_family_transf A I C
      (@comp_cat_fapp0 A B (Functor_oplax_cat I C) D F) i j u);

symbol nerve_realize_graph_generator_path [B C : Cat] [F G : τ (Functor B C)]
  (L : τ (@LaxTransfor B C F G))
  : τ (@= (@Transf B C F G)
      (@diagram_oplax_family_transf B WalkingArrow_cat C
        (@comp_cat_fapp0 B (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C)
          (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L))
        walking_arrow_src walking_arrow_tgt walking_arrow_generator)
      (@lax_transfor B C F G L))
≔ @eq_trans (@Transf B C F G)
    (@diagram_oplax_family_transf B WalkingArrow_cat C
      (@comp_cat_fapp0 B (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C)
        (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L))
      walking_arrow_src walking_arrow_tgt walking_arrow_generator)
    (@nerve_graph_universal_cell B C F G L) (@lax_transfor B C F G L)
    (@nerve_oplax_reindex_generator_path B (@LaxArrow_cat C) WalkingArrow_cat C
      (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L)
      walking_arrow_src walking_arrow_tgt walking_arrow_generator)
    (@nerve_graph_universal_path B C F G L);

// Reconstruct the actual realized graph using whole endpoint/generator beta
// and source generation. No inverse equation is declared as a primitive.
symbol nerve_realize_graph_path [B C : Cat] [F G : τ (Functor B C)]
  (L : τ (@LaxTransfor B C F G))
  : τ (@= (Functor B (Functor_oplax_cat WalkingArrow_cat C))
      (@comp_cat_fapp0 B (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C)
        (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L))
      (@transf_arrow_diagram_func B C F G (@lax_transfor B C F G L)))
≔ @eq_trans (Functor B (Functor_oplax_cat WalkingArrow_cat C))
    (@comp_cat_fapp0 B (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C)
      (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L))
    (@transf_arrow_diagram_func B C F G
      (@diagram_oplax_family_transf B WalkingArrow_cat C
        (@comp_cat_fapp0 B (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C)
          (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L))
        walking_arrow_src walking_arrow_tgt walking_arrow_generator))
    (@transf_arrow_diagram_func B C F G (@lax_transfor B C F G L))
    (@eq_sym (Functor B (Functor_oplax_cat WalkingArrow_cat C)) _ _
      (@nerve_walking_oplax_family_reconstruction_path B C
        (@comp_cat_fapp0 B (@LaxArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C)
          (nerve_walking_realize_func C) (@gray_transf_graph_func B C F G L))))
    (@eq_ap (@Transf B C F G) (Functor B (Functor_oplax_cat WalkingArrow_cat C))
      (λ eta : τ (@Transf B C F G), @transf_arrow_diagram_func B C F G eta)
      _ _ (@nerve_realize_graph_generator_path B C F G L));

// The same reconstruction specialized to the whole evaluator.
symbol nerve_walking_evaluator_reconstruction_path (C : Cat)
  : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat C)
      (Functor_oplax_cat WalkingArrow_cat C))
      (@transf_arrow_diagram_func (Functor_oplax_cat WalkingArrow_cat C) C
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)
        (nerve_walking_eval_transf C))
      (@id_func (Functor_oplax_cat WalkingArrow_cat C)))
≔ @nerve_walking_oplax_family_reconstruction_path
    (Functor_oplax_cat WalkingArrow_cat C) C
    (@id_func (Functor_oplax_cat WalkingArrow_cat C));

symbol nerve_walking_realize_observe_path (C : Cat)
  : τ (@= (Functor (Functor_oplax_cat WalkingArrow_cat C)
      (Functor_oplax_cat WalkingArrow_cat C))
      (@comp_cat_fapp0 (Functor_oplax_cat WalkingArrow_cat C) (@LaxArrow_cat C)
        (Functor_oplax_cat WalkingArrow_cat C)
        (nerve_walking_realize_func C) (nerve_walking_observe_func C))
      (@id_func (Functor_oplax_cat WalkingArrow_cat C)))
≔ @eq_trans (Functor (Functor_oplax_cat WalkingArrow_cat C)
    (Functor_oplax_cat WalkingArrow_cat C))
    (@comp_cat_fapp0 (Functor_oplax_cat WalkingArrow_cat C) (@LaxArrow_cat C)
      (Functor_oplax_cat WalkingArrow_cat C)
      (nerve_walking_realize_func C) (nerve_walking_observe_func C))
    (@transf_arrow_diagram_func (Functor_oplax_cat WalkingArrow_cat C) C
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)
      (@lax_transfor _ _ _ _ (nerve_walking_eval_lax C)))
    (@id_func (Functor_oplax_cat WalkingArrow_cat C))
    (@nerve_realize_graph_path (Functor_oplax_cat WalkingArrow_cat C) C
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
      (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)
      (nerve_walking_eval_lax C))
    (@eq_trans (Functor (Functor_oplax_cat WalkingArrow_cat C)
      (Functor_oplax_cat WalkingArrow_cat C))
      (@transf_arrow_diagram_func (Functor_oplax_cat WalkingArrow_cat C) C
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)
        (@lax_transfor _ _ _ _ (nerve_walking_eval_lax C)))
      (@transf_arrow_diagram_func (Functor_oplax_cat WalkingArrow_cat C) C
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
        (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)
        (nerve_walking_eval_transf C))
      (@id_func (Functor_oplax_cat WalkingArrow_cat C))
      (@eq_ap (@Transf (Functor_oplax_cat WalkingArrow_cat C) C
          (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
          (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt))
        (Functor (Functor_oplax_cat WalkingArrow_cat C) (Functor_oplax_cat WalkingArrow_cat C))
        (λ eta : τ (@Transf (Functor_oplax_cat WalkingArrow_cat C) C
          (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
          (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt)),
          @transf_arrow_diagram_func (Functor_oplax_cat WalkingArrow_cat C) C
            (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_src)
            (@diagram_oplax_evaluation_at_func WalkingArrow_cat C walking_arrow_tgt) eta)
        _ _ (@make_lax_transfor_carrier_path _ _ _ _ (nerve_walking_eval_transf C)
          (@nerve_default_lax_profile _ _ _ _ (nerve_walking_eval_transf C))))
      (nerve_walking_evaluator_reconstruction_path C));
