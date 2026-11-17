/*
  Native nerve construction and laws.
  Audited source: native_cart_valued_action_paths.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_strict_functor_actions;

symbol native_cart_valued_composition_path [A : Cat]
 (F : τ (Functor A Cat_cart)) [x y z : τ (Obj A)]
 (g : τ (Hom A y z)) (f : τ (Hom A x y))
 : τ (@= (Functor (fapp0 F x) (fapp0 F z))
    (@fapp1_fapp0 A Cat_cart F x z (@comp_fapp0 A x y z g f))
    (@comp_cat_fapp0 (fapp0 F x) (fapp0 F y) (fapp0 F z)
      (@fapp1_fapp0 A Cat_cart F y z g) (@fapp1_fapp0 A Cat_cart F x y f)))
≔ @functor_composition_path A Cat_cat
    (@comp_cat_fapp0 A Cat_cart Cat_cat Cat_cart_include F) x y z g f;
