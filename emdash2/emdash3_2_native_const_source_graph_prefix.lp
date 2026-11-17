/*
  Native nerve construction and laws.
  Audited source: native_const_source_graph_prefix.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_gray_transformation_graph;
require open emdash.emdash3_2_cubical_internalization;

// The inner total families are Cartesian; their ordinary views are used
// separately by the original internal-action input. Total fibre duality
// shifts the outer base from T(B) to O(B).
protected symbol comma_graph_source_raw_catd [B : Cat]
  : τ (Catd (Op_cat B))
≔ @homdc_edge_catd B B (@hom_int B B (@id_func B));

protected symbol comma_graph_source_catd [B : Cat]
  : τ (Catd (TotalOp_cat B))
≔ @hom_identity_graph_catd B;

protected symbol comma_graph_middle_inner_cart [B C : Cat]
  (F G : τ (Functor B C))
  : τ (Functor (Op_cat B) (Functor_cart_cat B Cat_cart))
≔ @comp_cat_fapp0 (Op_cat B) (Op_cat C) (Functor_cart_cat B Cat_cart)
    (@hom_int C B G) (@Op_func B C F);

// Same whole family after the existing inclusion; no new comparison data.
protected symbol comma_graph_middle_inner_catd [B C : Cat]
  (F G : τ (Functor B C))
  : τ (Functor (Op_cat B) (Catd_cat B))
≔ @comp_cat_fapp0 (Op_cat B) (Functor_cart_cat B Cat_cart) (Catd_cat B)
    (Functor_cart_include B Cat_cart) (@comma_graph_middle_inner_cart B C F G);

protected symbol comma_graph_middle_raw_catd [B C : Cat]
  (F G : τ (Functor B C))
  : τ (Catd (Op_cat B))
≔ @comp_cat_fapp0 (Op_cat B) (Functor_cart_cat B Cat_cart) Cat_cart
    (@Sigma_coeff_func B) (@comma_graph_middle_inner_cart B C F G);

protected symbol comma_graph_middle_catd [B C : Cat]
  (F G : τ (Functor B C))
  : τ (Catd (TotalOp_cat B))
≔ @TotalOp_catd (Op_cat B) (@comma_graph_middle_raw_catd B C F G);

protected symbol comma_graph_target_base_catd [C : Cat]
  : τ (Catd (TotalOp_cat C))
≔ @homdc_op_edge_catd C C (@hom_int C C (@id_func C));

protected symbol comma_graph_target_catd [B C : Cat]
  (F : τ (Functor B C))
  : τ (Catd (TotalOp_cat B))
≔ @Pullback_catd (TotalOp_cat B) (TotalOp_cat C)
    (@comma_graph_target_base_catd C) (@TotalOp_func B C F);

// Pointwise opposite turns that whole transformation into the displayed map
// Admitted internal actions are strict in x, with the original generally
// lax displayed y-components. Arbitrary two-direction lax Theta is excluded.
protected symbol comma_graph_sigma_parameter_funcd [B C : Cat]
  [F G : τ (Functor B C)]
  (theta : τ (Hom (Functor_cart_cat (Op_cat B) (Catd_cat B))
    (@hom_int_view B B (@id_func B)) (@comma_graph_middle_inner_catd B C F G)))
  : τ (Hom (Functor_cart_cat (Op_cat B) Cat_cart)
      (@comma_graph_source_raw_catd B) (@comma_graph_middle_raw_catd B C F G))
≔ @Sigma_parameter_funcd (Op_cat B) B (@hom_int B B (@id_func B))
    (@comma_graph_middle_inner_cart B C F G) theta;

// Total fibre duality now consumes the actual admitted whole map.
protected symbol comma_graph_sigma_op_funcd [B C : Cat]
  [F G : τ (Functor B C)]
  (theta : τ (Hom (Functor_cart_cat (Op_cat B) (Catd_cat B))
    (@hom_int_view B B (@id_func B)) (@comma_graph_middle_inner_catd B C F G)))
  : τ (@Functord (TotalOp_cat B)
      (@comma_graph_source_catd B) (@comma_graph_middle_catd B C F G))
≔ @strict_transfor _ _ _ _
    (@TotalOp_funcd (Op_cat B)
      (@comma_graph_source_raw_catd B) (@comma_graph_middle_raw_catd B C F G)
      (@comma_graph_sigma_parameter_funcd B C F G theta));

protected symbol comma_graph_identity_sec [B : Cat]
  : τ (Obj (@Pi_cat (TotalOp_cat B) (@comma_graph_source_catd B)))
≔ @hom_identity_graph_sec B;

protected symbol comma_graph_middle_sec [B C : Cat]
  [F G : τ (Functor B C)]
  (theta : τ (Hom (Functor_cart_cat (Op_cat B) (Catd_cat B))
    (@hom_int_view B B (@id_func B)) (@comma_graph_middle_inner_catd B C F G)))
  : τ (Obj (@Pi_cat (TotalOp_cat B) (@comma_graph_middle_catd B C F G)))
≔ @section_postcomp_sec (TotalOp_cat B)
    (@comma_graph_source_catd B) (@comma_graph_middle_catd B C F G)
    (@comma_graph_sigma_op_funcd B C F G theta) (@comma_graph_identity_sec B);

// The represented C-family at the varying source F[x].
// Cartesian represented family, with its existing ordinary input view.
protected symbol comma_graph_rep_cart [B C : Cat] (F : τ (Functor B C))
  : τ (Functor (Op_cat B) (Functor_cart_cat C Cat_cart))
≔ @comp_cat_fapp0 (Op_cat B) (Op_cat C) (Functor_cart_cat C Cat_cart)
    (@hom_int C C (@id_func C)) (@Op_func B C F);

protected symbol comma_graph_basechange_source_catd [B C : Cat]
  (F G : τ (Functor B C))
  : τ (Catd (Op_cat B))
≔ @comp_cat_fapp0 (Op_cat B) (Functor_cart_cat C Cat_cart) Cat_cart
    (@Sigma_pullback_coeff_source B C G) (@comma_graph_rep_cart B C F);

protected symbol comma_graph_target_raw_catd [B C : Cat] (F : τ (Functor B C))
  : τ (Catd (Op_cat B))
≔ @comp_cat_fapp0 (Op_cat B) (Op_cat C) Cat_cart
    (@homdc_edge_catd C C (@hom_int C C (@id_func C))) (@Op_func B C F);

// Existing Cartesian prewhiskering of the admitted base-change map.
protected symbol comma_graph_basechange_transf [B C : Cat]
  (F G : τ (Functor B C))
  : τ (Hom (Functor_cart_cat (Op_cat B) Cat_cart)
      (@comma_graph_basechange_source_catd B C F G) (@comma_graph_target_raw_catd B C F))
≔ @hom_precomp_along_fapp1_fapp0 Cat_cart Cat_cart (@id_func Cat_cart)
    Cat_cart (Op_cat B) (Functor_cart_cat C Cat_cart) (@comma_graph_rep_cart B C F)
    (@Sigma_pullback_coeff_source B C G) (@Sigma_coeff_func C)
    (@sigma_pullback_coeff_transf B C G);

protected symbol comma_graph_basechange_op_raw_funcd [B C : Cat]
  (F G : τ (Functor B C))
  : τ (@Functord (TotalOp_cat B)
      (@TotalOp_catd (Op_cat B) (@comma_graph_basechange_source_catd B C F G))
      (@TotalOp_catd (Op_cat B) (@comma_graph_target_raw_catd B C F)))
≔ @strict_transfor _ _ _ _
    (@TotalOp_funcd (Op_cat B)
      (@comma_graph_basechange_source_catd B C F G) (@comma_graph_target_raw_catd B C F)
      (@comma_graph_basechange_transf B C F G));

protected symbol comma_graph_basechange_op_funcd [B C : Cat]
  (F G : τ (Functor B C))
  : τ (@Functord (TotalOp_cat B)
      (@comma_graph_middle_catd B C F G) (@comma_graph_target_catd B C F))
// The two reframings above are identities of proof-time-equal families.
// Keep the same actual map without inserting those identities as runtime cuts.
≔ @comma_graph_basechange_op_raw_funcd B C F G;

// Complete the original section/base-change/total-duality pipeline.
protected symbol comma_graph_target_sec [B C : Cat]
  [F G : τ (Functor B C)]
  (theta : τ (Hom (Functor_cart_cat (Op_cat B) (Catd_cat B))
    (@hom_int_view B B (@id_func B)) (@comma_graph_middle_inner_catd B C F G)))
  : τ (Obj (@Pi_cat (TotalOp_cat B) (@comma_graph_target_catd B C F)))
≔ @section_postcomp_sec (TotalOp_cat B)
    (@comma_graph_middle_catd B C F G) (@comma_graph_target_catd B C F)
    (@comma_graph_basechange_op_funcd B C F G)
    (@comma_graph_middle_sec B C F G theta);

// Keep the public generic Hom owner stable. Its object observation uses
// the existing capped square beta. The Sigma implementation remains a whole
// proof-time comparison below, not an eager expansion of every higher action.

// Whole construction view. Keep both totalization factors, every family
// and the entire original internal-action section as residual obligations.
unif_rule @gray_transf_graph_func $B $C $F $G $L
  ≡ @comp_fapp0 Cat_cat _ _ _
      (@CoAbove2_func _ _ (@Op_func _ _ (@sigma_pullback_total_func $A $K $H $E)))
      (@CoAbove2_func _ _ (@Op_func _ _ (@section_total_func $A0 $V $s)))
  ↪ [ $A ≡ TotalOp_cat $B; $A0 ≡ TotalOp_cat $B; $K ≡ TotalOp_cat $C;
      $H ≡ @TotalOp_func $B $C $F;
      $E ≡ @comma_graph_target_base_catd $C;
      $V ≡ @comma_graph_target_catd $B $C $F;
      $s ≡ @comma_graph_target_sec $B $C $F $G
        (@tapp1_int_cart $B $C $F $G (@lax_transfor $B $C $F $G $L)) ];

// Constant-source PathOut constructor: preserve the original semantic body
// for its complete Hom action, with a stable whole owner for target beta.
// The target agreement below is a declared constructor law, not a result
// inferred from objectwise or capped-arrow computations.
injective symbol native_const_source_pathout_func [K C : Cat]
  (a : τ (Obj C)) (G : τ (Functor K C))
  (eta : τ (@Transf K C (@Const_func K C a) G))
  : τ (Functor K (@PathOut_cat C a));

// The pre-existing constant-source graph implementation, unchanged.
symbol native_const_source_pathout_body [K C : Cat]
  (a : τ (Obj C)) (G : τ (Functor K C))
  (eta : τ (@Transf K C (@Const_func K C a) G))
  : τ (Functor K (@PathOut_cat C a))
≔ @TotalOp_func (TotalOp_cat K) (TotalOp_cat (@PathOut_cat C a))
    (@comp_cat_fapp0 (TotalOp_cat K)
      (@Sigma_cat (TotalOp_cat K) (@comma_graph_target_catd K C (@Const_func K C a)))
      (TotalOp_cat (@PathOut_cat C a))
      (@Product_projR_func (TotalOp_cat K) (TotalOp_cat (@PathOut_cat C a)))
      (@section_total_func (TotalOp_cat K) (@comma_graph_target_catd K C (@Const_func K C a))
        (@comma_graph_target_sec K C (@Const_func K C a) G
          (@tapp1_int_cart K C (@Const_func K C a) G eta))));

// Successive observations retain the actual transformation and its action.
rule @fapp0 _ _ (@native_const_source_pathout_func $K $C $a $G $eta) $x
  ↪ @pathout_obj $C $a (fapp0 $G $x)
      (@tapp0_fapp0 $K $C (@Const_func $K $C $a) $G $x $eta);

rule @fapp1_func _ _ (@native_const_source_pathout_func $K $C $a $G $eta) $x $y
  ↪ @fapp1_func $K (@PathOut_cat $C $a)
      (@native_const_source_pathout_body $K $C $a $G $eta) $x $y;

rule @fapp1_fapp0 _ _ (@native_const_source_pathout_func $K $C $a $G $eta) $x $y $p
  ↪ @fapp1_fapp0 $K (@PathOut_cat $C $a)
      (@native_const_source_pathout_body $K $C $a $G $eta) $x $y $p;

// Whole constructor target beta, proof-time only. The family guard singles
// out the actual PathOut projection without a reducible family LHS pattern.
// lhs-audit: keep Cat_cat -- this is composition of category functors.
unif_rule @comp_fapp0 Cat_cat _ _ _
    (@Sigma_proj1_func _ $E)
    (@native_const_source_pathout_func _ $C $a $G _)
  ≡ $G
  ↪ [ $E ≡ @Rep_catd $C $a ];
