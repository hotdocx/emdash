/*
  Native nerve construction and laws.
  Audited source: native_cart_inverse_component_data.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cart_valued_action_paths;

symbol native_cart_inverse_component_data [A B : Cat]
 (e f : τ (Functor A B)) (d : τ (Functor B A))
 (p : τ (@= (Functor A B) e f))
 (left_law : τ (@= (Functor A A) (@comp_cat_fapp0 A B A d f) (@id_func A)))
 (right_law : τ (@= (Functor B B) (@comp_cat_fapp0 B A B f d) (@id_func B)))
 : τ (@OmegaEquivAlong Cat_cart A B e)
≔ @omega_equiv_along_intro Cat_cart A B e d d
    (@eq_trans (Functor A A) (@comp_fapp0 Cat_cart A B A d e)
      (@comp_cat_fapp0 A B A d e) (@id_func A)
      (@native_cart_valued_composition_path Cat_cart (@id_func Cat_cart) A B A d e)
      (@eq_trans (Functor A A) (@comp_cat_fapp0 A B A d e) (@comp_cat_fapp0 A B A d f) (@id_func A)
        (@eq_ap (Functor A B) (Functor A A) (λ h, @comp_cat_fapp0 A B A d h) e f p) left_law))
    (@eq_trans (Functor B B) (@comp_fapp0 Cat_cart B A B e d)
      (@comp_cat_fapp0 B A B e d) (@id_func B)
      (@native_cart_valued_composition_path Cat_cart (@id_func Cat_cart) B A B e d)
      (@eq_trans (Functor B B) (@comp_cat_fapp0 B A B e d) (@comp_cat_fapp0 B A B f d) (@id_func B)
        (@eq_ap (Functor A B) (Functor B B) (λ h, @comp_cat_fapp0 B A B h d) e f p) right_law));
