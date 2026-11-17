/*
  Native nerve construction and laws.
  Audited source: native_constant_diagram_exchange.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_diagram_evaluation;

// Generic double exchange, with the complete original family retained.
symbol native_shape_double_lax_path [K S C : Cat]
  (D : τ (Functor K (Functor_cat S C)))
  : τ (@= (Functor K (Functor_cat S C))
      (@diagram_oplax_family_shape_func S K C (@diagram_family_shape_func K S C D)) D)
≔ @eq_refl _ _;

// Whole parameter reindexing for the opposite-profile exchange.
symbol native_oplax_shape_reindex_path [A K S C : Cat]
  (D : τ (Functor K (Functor_oplax_cat S C))) (F : τ (Functor A K))
  : τ (@= (Functor S (Functor_cat A C))
      (@diagram_oplax_family_shape_func A S C
        (@comp_cat_fapp0 A K (Functor_oplax_cat S C) D F))
      (@comp_cat_fapp0 S (Functor_cat K C) (Functor_cat A C)
        (@comp_cat_con_func A K C F) (@diagram_oplax_family_shape_func K S C D)))
≔ @eq_refl _ _;

// This is a defined constructor, with no new inverse or evaluation axiom.
symbol native_constant_diagram_exchange (S C : Cat)
  : τ (Functor C (Functor_oplax_cat S C))
≔ @diagram_family_shape_func S C C
    (@Const_func S (Functor_cat C C) (@id_func C));

// Structural total-duality compatibility of the canonical constant diagram.
// The actual evaluator and transformed precomposition are retained. I,J are
// the encoded Odd(S),Odd(C); the explicit involution recovers the parameters.
// This matches only the constant-identity input, not an arbitrary diagram.
unif_rule
  @comp_fapp0 Cat_cat _ _ _
    (@comp_fapp0 Cat_cat _ _ _
      (@OddDual_func _ _ (TotalOp_func_func $I $J)) $M)
    (@CoAbove2_func _ _ (@Op_func _ _ (@diagram_evaluation_func $C $C)))
  ≡ @comp_fapp0 Cat_cat _ _ _ $P (@diagram_evaluation_func $C0 $C0)
  ↪ [ $C ≡ OddDual_cat $J; $C0 ≡ TotalOp_cat $C;
      $M ≡ @TotalOp_func
        (Functor_oplax_cat (Functor_cat $C $C) $C)
        (Functor_oplax_cat (OddDual_cat $I) $C)
        (@oplax_precomp_func (OddDual_cat $I) (Functor_cat $C $C) $C
          (@Const_func (OddDual_cat $I) (Functor_cat $C $C) (@id_func $C)));
      $P ≡ @oplax_precomp_func (TotalOp_cat (OddDual_cat $I)) (Functor_cat $C0 $C0) $C0
        (@Const_func (TotalOp_cat (OddDual_cat $I)) (Functor_cat $C0 $C0) (@id_func $C0)) ];

symbol native_constant_diagram_exchange_path [K S C : Cat] (F : τ (Functor K C))
  : τ (@= (Functor S (Functor_cat K C))
      (@diagram_oplax_family_shape_func K S C
        (@comp_cat_fapp0 K C (Functor_oplax_cat S C) (native_constant_diagram_exchange S C) F))
      (@Const_func S (Functor_cat K C) F))
≔ @eq_trans _ _ _ _
    (@native_oplax_shape_reindex_path K C S C (native_constant_diagram_exchange S C) F)
    (@eq_ap (Functor S (Functor_cat C C)) (Functor S (Functor_cat K C))
      (λ D, @comp_cat_fapp0 S (Functor_cat C C) (Functor_cat K C) (@comp_cat_con_func K C C F) D)
      _ _ (@native_shape_double_lax_path S C C (@Const_func S (Functor_cat C C) (@id_func C))));
