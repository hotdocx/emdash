/*
  Native nerve construction and laws.
  Audited source: native_pointed_section.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_pointed_observer_data;

symbol native_oplax_decode [A B : Cat] (H : τ (Obj (Functor_oplax_cat A B)))
 : τ (Functor A B)
≔ @OddDual_func (OddDual_cat A) (OddDual_cat B) H;

symbol native_pointed_path_family (A B : Cat) (a : τ (Obj A))
 : τ (Catd (TotalOp_cat (Functor_oplax_cat A B)))
≔ @Pullback_catd (TotalOp_cat (Functor_oplax_cat A B)) (TotalOp_cat B)
    (@TotalOp_catd (Op_cat B)
      (@native_sigma_diagram_family (Op_cat B) (@PathOut_cat A a) (@PathOut_cat_func B)))
    (@TotalOp_func (Functor_oplax_cat A B) B (@diagram_oplax_evaluation_at_func A B a));

symbol native_pointed_section_value [A B : Cat] (a : τ (Obj A))
 (H : τ (Obj (Functor_oplax_cat A B)))
 : τ (Obj (Fibre_cat (native_pointed_path_family A B a) H))
≔ sigma_Snd (@native_pointed_observe_object A B a (@native_oplax_decode A B H));

// Whole coherent pointed section. No caller supplies a comparison or proof.
symbol native_pointed_path_section (A B : Cat) (a : τ (Obj A))
 : τ (Obj (@Pi_cat (TotalOp_cat (Functor_oplax_cat A B)) (native_pointed_path_family A B a)));

rule @tapp0_fapp0 _ Cat_cart _ _ $H (native_pointed_path_section $A $B $a)
 ↪ @Obj_func (Fibre_cat (native_pointed_path_family $A $B $a) $H)
     (@native_pointed_section_value $A $B $a $H);

rule @fdapp1_int_cell _ _ _ (native_pointed_path_section $A $B $a) $G $F $alpha Terminal_obj
 ↪ @native_oplax_pathout_lift $A $B
     (@native_oplax_decode $A $B $F) (@native_oplax_decode $A $B $G) $alpha $a;

// The whole observer is derived from the section, base change and total O.
symbol native_pointed_observe_func (A B : Cat) (a : τ (Obj A))
 : τ (Functor (Functor_oplax_cat A B) (native_pointed_diagram_cat A B a))
≔ @TotalOp_func (TotalOp_cat (Functor_oplax_cat A B))
    (@Sigma_cat (TotalOp_cat B)
      (@TotalOp_catd (Op_cat B)
        (@native_sigma_diagram_family (Op_cat B) (@PathOut_cat A a) (@PathOut_cat_func B))))
    (@comp_cat_fapp0 (TotalOp_cat (Functor_oplax_cat A B))
      (@Sigma_cat (TotalOp_cat (Functor_oplax_cat A B)) (native_pointed_path_family A B a))
      (@Sigma_cat (TotalOp_cat B)
        (@TotalOp_catd (Op_cat B)
          (@native_sigma_diagram_family (Op_cat B) (@PathOut_cat A a) (@PathOut_cat_func B))))
      (@sigma_pullback_total_func (TotalOp_cat (Functor_oplax_cat A B)) (TotalOp_cat B)
        (@TotalOp_func (Functor_oplax_cat A B) B (@diagram_oplax_evaluation_at_func A B a))
        (@TotalOp_catd (Op_cat B)
          (@native_sigma_diagram_family (Op_cat B) (@PathOut_cat A a) (@PathOut_cat_func B))))
      (@section_total_func (TotalOp_cat (Functor_oplax_cat A B)) (native_pointed_path_family A B a)
        (native_pointed_path_section A B a)));
