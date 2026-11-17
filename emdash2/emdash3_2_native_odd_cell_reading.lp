/*
  Native nerve construction and laws.
  Audited source: native_odd_cell_reading.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_diagram_evaluation;

// Odd reversal preserves dimension-two cell objects.
symbol native_odd_two_cell_read [C : Cat] [x y : τ (Obj C)]
 [f g : τ (Hom C x y)]
 (alpha : τ (Obj (Hom_cat (Hom_cat (OddDual_cat C) y x) f g)))
 : τ (Obj (Hom_cat (Hom_cat C x y) f g))
≔ alpha;
