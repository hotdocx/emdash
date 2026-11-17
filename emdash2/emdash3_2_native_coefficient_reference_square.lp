/*
  Native nerve construction and laws.
  Audited source: native_coefficient_reference_square.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_naturality;
require open emdash.emdash3_2_native_augmented_level_coefficients;
require open emdash.emdash3_2_native_nerve_coefficient_component_homs;

symbol native_coefficient_reference_hom_path
 (H J : τ (Functor Cat_cart Cat_cart))
 (U : τ (@StrictTransfor Cat_cart Cat_cart H J)) (A B : Cat)
 (a : τ (Functor (fapp0 H A) (fapp0 J A)))
 (b : τ (Functor (fapp0 H B) (fapp0 J B)))
 (pa : τ (@= (Functor (fapp0 H A) (fapp0 J A))
   (@tapp0_fapp0 Cat_cart Cat_cart H J A (@strict_transfor _ _ _ _ U)) a))
 (pb : τ (@= (Functor (fapp0 H B) (fapp0 J B))
   (@tapp0_fapp0 Cat_cart Cat_cart H J B (@strict_transfor _ _ _ _ U)) b))
 : τ (@= (Functor (Functor_cart_cat A B) (Functor_cart_cat (fapp0 H A) (fapp0 J B)))
    (@comp_cat_fapp0 _ _ _
      (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (fapp0 H A) (fapp0 H B) (fapp0 J B) b)
      (@fapp1_func Cat_cart Cat_cart H A B))
    (@comp_cat_fapp0 _ _ _
      (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (fapp0 J B) (fapp0 H A) (fapp0 J A) a)
      (@fapp1_func Cat_cart Cat_cart J A B)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@eq_ap (Functor (fapp0 H B) (fapp0 J B))
      (Functor (Functor_cart_cat A B) (Functor_cart_cat (fapp0 H A) (fapp0 J B)))
      (λ V, @comp_cat_fapp0 _ _ _
        (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart) (fapp0 H A) (fapp0 H B) (fapp0 J B) V)
        (@fapp1_func Cat_cart Cat_cart H A B)) _ _ pb))
    (@eq_trans _ _ _ _
      (@eq_sym _ _ _ (@native_coefficient_pre_hom_path Cat_cart Cat_cart H J U A B))
      (@eq_trans _ _ _ _ (@native_coefficient_post_hom_path Cat_cart Cat_cart H J U A B)
        (@eq_ap (Functor (fapp0 H A) (fapp0 J A))
          (Functor (Functor_cart_cat A B) (Functor_cart_cat (fapp0 H A) (fapp0 J B)))
          (λ V, @comp_cat_fapp0 _ _ _
            (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart) (fapp0 J B) (fapp0 H A) (fapp0 J A) V)
            (@fapp1_func Cat_cart Cat_cart J A B)) _ _ pa)));
