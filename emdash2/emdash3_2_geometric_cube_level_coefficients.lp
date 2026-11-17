/*
  Native nerve construction and laws.
  Audited source: geometric_cube_level_coefficients.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_coefficient_naturality;
require open emdash.emdash3_2_native_augmented_level_coefficients;
require open emdash.emdash3_2_native_nerve_coefficient_component_homs;
require open emdash.emdash3_2_native_comparison_coefficient_naturality;
require open emdash.emdash3_2_native_indexed_coefficient_inverse;
require open emdash.emdash3_2_strict_functor_actions;
require open emdash.emdash3_2;
require open emdash.emdash3_2_native_cube_coefficient_naturality;
require open emdash.emdash3_2_native_cube_level_coefficients;
require open emdash.emdash3_2_native_cart_valued_action_paths;
require open emdash.emdash3_2_native_profiled_inverse_selected;
require open emdash.emdash3_2_native_profiled_inverse_core;
require open emdash.emdash3_2_native_oplax_coefficient;

symbol geometric_cube_level_coeff (n : τ Nat_grpd) : τ (Functor Cat_cart Cat_cart)
≔ native_oplax_diagram_coeff (nerve_geometric_shape_cat n);

symbol geometric_cube_level_map_func (n : τ Nat_grpd) (A B : Cat)
 : τ (Functor (Functor_cart_cat A B)
     (Functor_cart_cat (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B n)))
≔ @fapp1_func Cat_cart Cat_cart (geometric_cube_level_coeff n) A B;

symbol geometric_cube_level_map [A B : Cat] (n : τ Nat_grpd) (F : τ (Functor A B))
 : τ (Functor (nerve_geometric_cube_cat A n) (nerve_geometric_cube_cat B n))
≔ fapp0 (geometric_cube_level_map_func n A B) F;
