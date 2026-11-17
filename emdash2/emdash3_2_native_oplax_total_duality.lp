/*
  Native nerve construction and laws.
  Audited source: native_oplax_total_duality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_diagram_evaluation;

symbol native_oplax_total_dual (S C : Cat)
  : τ (Functor (TotalOp_cat (Functor_oplax_cat S C))
      (Functor_oplax_cat (TotalOp_cat S) (TotalOp_cat C)))
≔ @OddDual_func
    (TotalOp_cat (Functor_cat (OddDual_cat S) (OddDual_cat C)))
    (Functor_cat (TotalOp_cat (OddDual_cat S)) (TotalOp_cat (OddDual_cat C)))
    (TotalOp_func_func (OddDual_cat S) (OddDual_cat C));
