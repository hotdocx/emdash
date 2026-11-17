/*
  Native nerve construction and laws.
  Audited source: native_simplex_triangle_controls.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_arrow_coefficient;

// Stage the strict default at a generic category before specializing the
// coefficient, whose id/comp carriers have their own native presentations.
symbol nerve_generic_functor_unit [A B : Cat] (F : τ (Functor A B)) (x : τ (Obj A))
  : τ (@= (Hom B (fapp0 F x) (fapp0 F x))
      (@fapp1_fapp0 A B F x x (@id A x)) (@id B (fapp0 F x)))
≔ @eq_refl (Hom B (fapp0 F x) (fapp0 F x)) (@id B (fapp0 F x));

symbol nerve_generic_functor_composition [A B : Cat] (F : τ (Functor A B))
  (x y z : τ (Obj A)) (p : τ (Hom A x y)) (q : τ (Hom A y z))
  : τ (@= (Hom B (fapp0 F x) (fapp0 F z))
      (@comp_fapp0 B (fapp0 F x) (fapp0 F y) (fapp0 F z)
        (@fapp1_fapp0 A B F y z q) (@fapp1_fapp0 A B F x y p))
      (@fapp1_fapp0 A B F x z (@comp_fapp0 A x y z q p)))
≔ @eq_refl (Hom B (fapp0 F x) (fapp0 F z))
    (@fapp1_fapp0 A B F x z (@comp_fapp0 A x y z q p));
