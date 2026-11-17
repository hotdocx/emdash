/*
  Native nerve construction and laws.
  Audited source: native_cube_nerve_component_evaluation.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_nerve_coefficient_roots;
require open emdash.emdash3_2;

symbol native_cube_nerve_component_evaluation (n : τ Nat_grpd)
 : τ (Functor NativeCubeNerveCartesianFamily_cat Cat_cart)
≔ @comp_cat_fapp0 NativeCubeNerveCartesianFamily_cat
    (Functor_cat (Op_cat SemiCubePlus_cat) Cat_cart) Cat_cart
    (@fapp0_func (Op_cat SemiCubePlus_cat) Cat_cart n)
    (Functor_cart_include (Op_cat SemiCubePlus_cat) Cat_cart);
