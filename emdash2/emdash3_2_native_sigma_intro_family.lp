/*
  Native nerve construction and laws.
  Audited source: native_sigma_intro_family.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_strict_functor_actions;
require open emdash.emdash3_2_sigma_fibre_inclusion;

// Derive the ordinary component law from an actual StrictTransfor.
symbol native_strict_component_path [A B : Cat] (F G : τ (Functor A B))
  (U : τ (@StrictTransfor A B F G)) [x y : τ (Obj A)] (p : τ (Hom A x y))
  : τ (@= (Hom B (fapp0 F x) (fapp0 G y))
      (@comp_fapp0 B (fapp0 F x) (fapp0 G x) (fapp0 G y)
        (@fapp1_fapp0 A B G x y p) (@tapp0_fapp0 A B F G x (@strict_transfor A B F G U)))
      (@comp_fapp0 B (fapp0 F x) (fapp0 F y) (fapp0 G y)
        (@tapp0_fapp0 A B F G y (@strict_transfor A B F G U)) (@fapp1_fapp0 A B F x y p)))
≔ @eq_refl _ _;
