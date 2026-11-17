/*
  Native nerve construction and laws.
  Audited source: native_coefficient_strict_hom_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_face_components;

symbol native_coefficient_pre_hom_path [K L : Cat] (F G : τ (Functor K L))
 (U : τ (@StrictTransfor K L F G)) (x y : τ (Obj K))
 : τ (@= (Functor (Hom_cat K x y) (Hom_cat L (fapp0 F x) (fapp0 G y)))
    (@tapp1_func K L F G x y (@strict_transfor K L F G U))
    (@comp_cat_fapp0 (Hom_cat K x y) (Hom_cat L (fapp0 F x) (fapp0 F y))
      (Hom_cat L (fapp0 F x) (fapp0 G y))
      (@hom_postcomp_func L L (@id_func L) (fapp0 F x) (fapp0 F y) (fapp0 G y)
        (@tapp0_fapp0 K L F G y (@strict_transfor K L F G U))) (@fapp1_func K L F x y)))
≔ @eq_refl _ _;

symbol native_coefficient_post_hom_path [K L : Cat] (F G : τ (Functor K L))
 (U : τ (@StrictTransfor K L F G)) (x y : τ (Obj K))
 : τ (@= (Functor (Hom_cat K x y) (Hom_cat L (fapp0 F x) (fapp0 G y)))
    (@tapp1_func K L F G x y (@strict_transfor K L F G U))
    (@comp_cat_fapp0 (Hom_cat K x y) (Hom_cat L (fapp0 G x) (fapp0 G y))
      (Hom_cat L (fapp0 F x) (fapp0 G y))
      (@hom_precomp_along_func L L (@id_func L) (fapp0 G y) (fapp0 F x) (fapp0 G x)
        (@tapp0_fapp0 K L F G x (@strict_transfor K L F G U))) (@fapp1_func K L G x y)))
≔ @eq_refl _ _;
