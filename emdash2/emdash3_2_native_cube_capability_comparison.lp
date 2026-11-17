/*
  Native nerve construction and laws.
  Audited source: native_cube_capability_comparison.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_eq1_evidence_property;
require open emdash.emdash3_2_cubical_arrow_functor;

symbol native_pseudo_evidence_is_prop [A B : Cat] (F : τ (Functor A B))
 : τ (IsPropGrpd (@IsPseudoFunctor A B F))
≔ @is_prop_pi _ _ (λ X : τ (Obj A),
    @is_prop_pi _ _ (λ Y : τ (Obj A),
      @is_prop_pi _ _ (λ Z : τ (Obj A),
        @is_prop_pi _ _ (λ g : τ (Hom A Y Z),
          @is_prop_pi _ _ (λ f : τ (Hom A X Y),
            @omega_equiv_along_evidence_is_prop
              (Hom_cat B (fapp0 F X) (fapp0 F Z)) _ _
              (@readable_pseudo_post_cell A B F X Y Z g f))))));

symbol native_arrow_capability_path [A B : Cat] (F : τ (Functor A B))
 (P Q : τ (@IsPseudoFunctor A B F))
 : τ (@= (Functor (LaxArrow_cat A) (LaxArrow_cat B))
    (@CubicalArrow_func A B F P) (@CubicalArrow_func A B F Q))
≔ @eq_ap (@IsPseudoFunctor A B F)
    (Functor (LaxArrow_cat A) (LaxArrow_cat B))
    (λ R : τ (@IsPseudoFunctor A B F), @CubicalArrow_func A B F R)
    P Q (is_contr_center (@native_pseudo_evidence_is_prop A B F P Q));
