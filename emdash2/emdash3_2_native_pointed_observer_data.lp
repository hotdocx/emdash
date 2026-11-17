/*
  Native nerve construction and laws.
  Audited source: native_pointed_observer_data.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_oplax_pathout;
require open emdash.emdash3_2_native_join_whole_source;
require open emdash.emdash3_2_native_recursive_simplex_step;

symbol native_pointed_diagram_cat (A B : Cat) (a : τ (Obj A)) : Cat
≔ native_join_parameter_cat (@PathOut_cat A a) B;

symbol native_pointed_observe_object [A B : Cat] (a : τ (Obj A)) (F : τ (Functor A B))
 : τ (Obj (native_pointed_diagram_cat A B a))
≔ @Struct_sigma (Obj B)
    (λ b : τ (Obj B), Obj (Functor_oplax_cat (@PathOut_cat A a) (@PathOut_cat B b)))
    (fapp0 F a) (@OddDual_func (@PathOut_cat A a) (@PathOut_cat B (fapp0 F a)) (@pathout_map_func A B F a));
