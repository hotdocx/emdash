/*
  Native nerve construction and laws.
  Audited source: native_oplax_precomp_composition.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_lift_composition_staged;

// Fixed oplax precomposition: stage OddDual distribution before its
// represented composition cuts, exactly as for the covariant lifting law.
symbol nerve_oplax_precomp_comp_path [A B C D : Cat]
  (F : τ (Functor A B)) (G : τ (Functor B C))
  : τ (@= (Functor (Functor_oplax_cat C D) (Functor_oplax_cat A D))
      (@comp_cat_fapp0 _ _ _ (@oplax_precomp_func A B D F) (@oplax_precomp_func B C D G))
      (@oplax_precomp_func A C D (@comp_cat_fapp0 A B C G F)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@nerve_odd_comp_path _ _ _
      (@comp_cat_con_func (OddDual_cat B) (OddDual_cat C) (OddDual_cat D) (@OddDual_func B C G))
      (@comp_cat_con_func (OddDual_cat A) (OddDual_cat B) (OddDual_cat D) (@OddDual_func A B F))))
    (@eq_ap _ _
      (λ H : τ (Functor (OddDual_cat A) (OddDual_cat C)),
        @OddDual_func (Functor_cat (OddDual_cat C) (OddDual_cat D))
          (Functor_cat (OddDual_cat A) (OddDual_cat D))
          (@comp_cat_con_func (OddDual_cat A) (OddDual_cat C) (OddDual_cat D) H))
      _ _ (@eq_sym _ _ _ (@nerve_odd_comp_path A B C F G)));
