/*
  Native nerve construction and laws.
  Audited source: native_empty_diagrams.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_shape_reindex_derived;
require open emdash.emdash3_2_native_discrete_source_functor_eta;
require open emdash.emdash3_2_native_terminal_contraction;
require open emdash.emdash3_2_iso_evidence_constructors;

symbol native_empty_shape : Cat ≔ Path_cat Empty_grpd;

symbol native_empty_is_set : τ (IsSetGrpd Empty_grpd)
≔ @prop_is_trunc_succ trunc_minus_one Empty_grpd empty_is_prop;

// The canonical empty functor uses the existing path-lift constructor.
symbol native_empty_func (C : Cat) : τ (Functor native_empty_shape C)
≔ @path_lift_fapp0 Empty_grpd C
    (λ e : τ Empty_grpd, @empty_elim (λ _ : τ Empty_grpd, Obj C) e);

// The actual oplax object keeps its encoded odd-dual source and target.
symbol native_empty_diagram (C : Cat) : τ (Obj (Functor_oplax_cat native_empty_shape C))
≔ @OddDual_func native_empty_shape C (native_empty_func C);

symbol native_empty_functor_path [C : Cat] (F G : τ (Functor native_empty_shape C))
 : τ (@= (Functor native_empty_shape C) F G)
≔ @native_path_set_functor_ext Empty_grpd native_empty_is_set C F G
    (λ e : τ Empty_grpd,
      @empty_elim (λ e : τ Empty_grpd, @= (Obj C) (fapp0 F e) (fapp0 G e)) e);

// Uniqueness at arbitrary whole parameter K, not only at diagram objects.
symbol native_empty_diagram_functor_path [K C : Cat]
 (F G : τ (Functor K (Functor_oplax_cat native_empty_shape C)))
 : τ (@= (Functor K (Functor_oplax_cat native_empty_shape C)) F G)
≔ @native_shape_reflect_oplax K native_empty_shape C F G
    (@native_empty_functor_path (Functor_cat K C)
      (@diagram_oplax_family_shape_func K native_empty_shape C F)
      (@diagram_oplax_family_shape_func K native_empty_shape C G));

symbol native_empty_diagram_encode (C : Cat)
 : τ (Functor Terminal_cat (Functor_oplax_cat native_empty_shape C))
≔ @Obj_func (Functor_oplax_cat native_empty_shape C) (native_empty_diagram C);

symbol native_empty_diagram_decode (C : Cat)
 : τ (Functor (Functor_oplax_cat native_empty_shape C) Terminal_cat)
≔ Terminal_func (Functor_oplax_cat native_empty_shape C);

symbol native_empty_diagram_beta (C : Cat)
 : τ (@= (Functor Terminal_cat Terminal_cat)
    (@comp_cat_fapp0 Terminal_cat (Functor_oplax_cat native_empty_shape C) Terminal_cat
      (native_empty_diagram_decode C) (native_empty_diagram_encode C)) (@id_func Terminal_cat))
≔ @nerve_terminal_valued_path Terminal_cat _ _;

symbol native_empty_diagram_eta (C : Cat)
 : τ (@= (Functor (Functor_oplax_cat native_empty_shape C) (Functor_oplax_cat native_empty_shape C))
    (@comp_cat_fapp0 (Functor_oplax_cat native_empty_shape C) Terminal_cat (Functor_oplax_cat native_empty_shape C)
      (native_empty_diagram_encode C) (native_empty_diagram_decode C))
    (@id_func (Functor_oplax_cat native_empty_shape C)))
≔ @native_empty_diagram_functor_path (Functor_oplax_cat native_empty_shape C) C _ _;
