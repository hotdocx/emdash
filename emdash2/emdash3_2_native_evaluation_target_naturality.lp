/*
  Native nerve construction and laws.
  Audited source: native_evaluation_target_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_fixed_whisker_interchange;
require open emdash.emdash3_2_native_sigma_intro_family;
require open emdash.emdash3_2_native_terminal_valued_comparison;
require open emdash.emdash3_2_native_sigma_diagram_total;
require open emdash.emdash3_2_native_negative_diagram_total;
require open emdash.emdash3_2_native_join_whole_source;

symbol native_oplax_postcomp_func [K A B : Cat] (F : τ (Functor A B))
  : τ (Functor (Functor_oplax_cat K A) (Functor_oplax_cat K B))
≔ @OddDual_func (Functor_cat (OddDual_cat K) (OddDual_cat A))
    (Functor_cat (OddDual_cat K) (OddDual_cat B))
    (@comp_cat_cov_func (OddDual_cat K) (OddDual_cat A) (OddDual_cat B) (@OddDual_func A B F));

symbol native_evaluation_target_path [S A B : Cat] (F : τ (Functor A B))
  : τ (@= (Functor S (Functor_oplax_cat (Functor_cat S A) B))
      (@comp_cat_fapp0 _ _ _ (@native_oplax_postcomp_func (Functor_cat S A) A B F)
        (@diagram_evaluation_func S A))
      (@comp_cat_fapp0 _ _ _
        (@oplax_precomp_func (Functor_cat S A) (Functor_cat S B) B (@comp_cat_cov_func S A B F))
        (@diagram_evaluation_func S B)))
≔ @eq_refl _ _;

symbol native_oplax_evaluation_target_path [S A B : Cat] (F : τ (Functor A B))
  : τ (@= (Functor S (Functor_cat (Functor_oplax_cat S A) B))
      (@comp_cat_fapp0 _ _ _ (@comp_cat_cov_func (Functor_oplax_cat S A) A B F)
        (@diagram_oplax_evaluation_func S A))
      (@comp_cat_fapp0 _ _ _
        (@comp_cat_con_func (Functor_oplax_cat S A) (Functor_oplax_cat S B) B
          (@native_oplax_postcomp_func S A B F))
        (@diagram_oplax_evaluation_func S B)))
≔ @eq_ap
    (Functor (OddDual_cat S)
      (Functor_oplax_cat (Functor_cat (OddDual_cat S) (OddDual_cat A)) (OddDual_cat B)))
    (Functor S (Functor_cat (Functor_oplax_cat S A) B))
    (λ H, @OddDual_func _ _ H) _ _
    (@native_evaluation_target_path (OddDual_cat S) (OddDual_cat A) (OddDual_cat B) (@OddDual_func A B F));
