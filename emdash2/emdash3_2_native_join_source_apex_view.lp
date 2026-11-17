/*
  Native nerve construction and laws.
  Audited source: native_join_source_apex_view.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_sigma_intro_family;
require open emdash.emdash3_2_native_terminal_valued_comparison;
require open emdash.emdash3_2_native_exchange_target_naturality;
require open emdash.emdash3_2_native_constant_diagram_exchange;

// Keep the actual postprojection, input diagram and mixed evaluator. The
// constraints specialize exactly to native_join_source_apex_path, already
// derived in an earlier module with this view absent.
unif_rule
  @comp_fapp0 Cat_cat _ _ _
    (@comp_fapp0 Cat_cat _ _ _
      (@hom_postcomp_func Cat_cat Cat_cat (@id Cat_cat Cat_cat) $X $N $C
        (@CoAbove2_func _ _ (@Op_func _ _ (@Sigma_proj1_func $K $E))))
      (@hom_precomp_along_func Cat_cat Cat_cat (@id Cat_cat Cat_cat) $N0 $X0 $G $D))
    (@OddDual_func _ _ (@diagram_evaluation_func $I $J))
  ≡ @Const_func $S (Functor_cat $X1 $C1) $A
  ↪ [ $C1 ≡ $C; $X0 ≡ $X; $X1 ≡ $X; $N0 ≡ $N;
      $I ≡ OddDual_cat $S; $J ≡ OddDual_cat $N;
      $N ≡ LaxArrow_cat $C; $X ≡ native_join_parameter_cat $S $C;
      $G ≡ Functor_oplax_cat $S $N; $K ≡ TotalOp_cat $C;
      $E ≡ @homdc_op_edge_catd $C $C (@hom_int $C $C (@id_func $C));
      $D ≡ native_join_arrow_diagram $S $C;
      $A ≡ native_join_apex_func $S $C ];
