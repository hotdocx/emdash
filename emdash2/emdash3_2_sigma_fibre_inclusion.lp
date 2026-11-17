/* A fixed fibre enters the existing Sigma via constant base change.
   The generic constant-pullback and totalization owners supply computation. */
require open emdash.emdash3_2;

symbol sigma_fibre_inclusion_func [K : Cat] (E : τ (Catd K)) (k : τ (Obj K))
  : τ (Functor (Fibre_cat E k) (@Sigma_cat K E))
≔ @comp_cat_fapp0 (Fibre_cat E k)
    (@Sigma_cat Terminal_cat (@Pullback_catd Terminal_cat K E (@Const_func Terminal_cat K k)))
    (@Sigma_cat K E)
    (@sigma_pullback_total_func Terminal_cat K (@Const_func Terminal_cat K k) E)
    (@Product_pair_grpd (Functor (Fibre_cat E k) Terminal_cat) (Functor (Fibre_cat E k) (Fibre_cat E k))
      (@Const_func (Fibre_cat E k) Terminal_cat Terminal_obj) (@id_func (Fibre_cat E k)));

// The canonical inclusion into a Sigma Hom, at its actual base arrow p.
// The body is the total dual of the existing fixed-fibre inclusion.
symbol sigma_intro_transport_hom_func [K : Cat] (E : τ (Catd K))
  [x y : τ (Obj K)] (p : τ (Hom K x y))
  (u : τ (Obj (Fibre_cat E x))) (v : τ (Obj (Fibre_cat E y)))
  : τ (Functor
      (Hom_cat (Fibre_cat E y) (fapp0 (@catd_transport_func K E x y p) u) v)
      (Hom_cat (@Sigma_cat K E) (Struct_sigma x u) (Struct_sigma y v)))
≔ @TotalOp_func
    (Fibre_cat (@TotalOp_catd (Op_cat (Hom_cat K x y))
      (@homd_ K E E (@id_funcd K E) x u y v)) p)
    (@Sigma_cat (TotalOp_cat (Hom_cat K x y))
      (@TotalOp_catd (Op_cat (Hom_cat K x y)) (@homd_ K E E (@id_funcd K E) x u y v)))
    (@sigma_intro_tapp0_func (TotalOp_cat (Hom_cat K x y))
      (@TotalOp_catd (Op_cat (Hom_cat K x y)) (@homd_ K E E (@id_funcd K E) x u y v)) p);

// Canonical Sigma introduction at the complete intrinsic index. It is
// built by the same introduction on the actual negative Sigma-Hom family.
// This refines a constructor; no independent laxity cell or inverse is input.
/* Recursive intrinsic index of the actual Sigma introduction. */

symbol native_sigma_intro_index [K : Cat] (E : τ (Catd K))
 (x y : τ (Obj K)) (u : τ (Obj (Fibre_cat E x))) (v : τ (Obj (Fibre_cat E y)))
 : τ (Obj (Hom_cat (Homd_index_cat (Hom_cat K x y))
   (fapp0 (@homd_id_tgt_func K E x u y) v)
   (fapp0 (@homd_ff_tgt_func K E (@Const_catd K (@Sigma_cat K E))
      (@sigma_intro_transf K E) x u y) v)))
≔ let J : Cat ≔ Hom_cat K x y in
  let R : τ (Catd (TotalOp_cat J)) ≔
    @TotalOp_catd (Op_cat J) (@homd_ K E E (@id_funcd K E) x u y v) in
  @fapp1_fapp0 (Catd_cat (TotalOp_cat J)) (CoAbove2_cat (Homd_index_cat J))
    (Homd_index_from_total_family_func J)
    R (@Const_catd (TotalOp_cat J) (@Sigma_cat (TotalOp_cat J) R))
    (@sigma_intro_transf (TotalOp_cat J) R);

symbol native_sigma_intro_hom_component [K : Cat] (E : τ (Catd K))
 (x y : τ (Obj K)) (u : τ (Obj (Fibre_cat E x))) (v : τ (Obj (Fibre_cat E y)))
 (p : τ (Hom K x y))
 : τ (Functor
   (Hom_cat (Fibre_cat E y) (fapp0 (@catd_transport_func K E x y p) u) v)
   (Hom_cat (@Sigma_cat K E) (Struct_sigma x u) (Struct_sigma y v)))
≔ @tapp0_fapp0 (Hom_cat K x y) (Op_cat Cat_cart) _ _ p
   (@native_sigma_intro_index K E x y u v);

// Whole intrinsic-index projection of the original introduction.
// The lower component/cell owners remain below in this same module.
// lhs-audit: keep 1,2 -- actual introduction source discriminates the
// constant-family case; infer the reducible constant-total target.
rule @fdapp1_int_presheaf_arrow $K $E _ (@sigma_intro_transf $K $E)
    $x $u $y $v
  ↪ @native_sigma_intro_index $K $E $x $y $u $v;

// Existing intrinsic-action owner: no separately supplied naturality cell.
rule @fdapp1_int_hom_func $K _ _ (@sigma_intro_transf $K $E) $x $y $p $u $v
  ↪ @sigma_intro_transport_hom_func $K $E $x $y $p $u $v;
rule @fdapp1_int_hom_fapp0 $K _ _ (@sigma_intro_transf $K $E) $x $y $p $u $v $alpha
  ↪ @sigma_arrow $K $E $x $y $u $v $p $alpha;

// Identity input of that same Hom action gives the existing native
// transport arrow. This is an extraction projection, not a new witness.
rule @fdapp1_int_cell $K _ _ (@sigma_intro_transf $K $E) $x $y $p $u
  ↪ @sigma_transport_arrow $K $E $x $y $p $u;

// The core owns the whole and capped fibre-Hom projections.
// Their identity-base component uses this same canonical Sigma inclusion.

// Whole Sigma/Product constructor beta: the constant fibre survives its
// canonical inclusion followed by the second projection. This is explicit
// core coherence, not a theorem inferred from the component controls.
// Runtime owners and arbitrary displayed transformations remain unchanged.
// lhs-audit: keep Catd_cat -- the comparison concerns displayed maps.
unif_rule @comp_fapp0 (Catd_cat $K) _ _ _
    (@strict_transfor _ _ _ _
      (@Const_transf $K0 _ _ _ (@Product_projR_func $K1 $B)))
    (@sigma_intro_transf $K2 $E)
  ≡ @id (Catd_cat $K3) $D
  ↪ [ $K0 ≡ $K; $K1 ≡ $K; $K2 ≡ $K; $K3 ≡ $K;
      $E ≡ @Const_catd $K $B; $D ≡ @Const_catd $K $B ];

// Ordinary-functor view of the existing terminal-source section. Keep the
// displayed constructor stable; expose only its ordinary projection ladder.
symbol sigma_intro_terminal_func (K : Cat) : τ (Functor K (Product_cat K Terminal_cat))
≔ @Product_pair_grpd (Functor K K) (Functor K Terminal_cat)
    (@id_func K) (@Const_func K Terminal_cat Terminal_obj);
rule @fapp0 _ _ (@sigma_intro_transf $K (@Const_catd $K Terminal_cat)) $k
  ↪ @Product_pair $K Terminal_cat $k Terminal_obj;
rule @fapp1_func _ _ (@sigma_intro_transf $K (@Const_catd $K Terminal_cat)) $x $y
  ↪ @fapp1_func $K (Product_cat $K Terminal_cat) (sigma_intro_terminal_func $K) $x $y;
rule @fapp1_fapp0 _ _ (@sigma_intro_transf $K (@Const_catd $K Terminal_cat)) $x $y $p
  ↪ @fapp1_fapp0 $K (Product_cat $K Terminal_cat) (sigma_intro_terminal_func $K) $x $y $p;

// The terminal-family introduction is the canonical graph of id_K.
// Whole proof-time view only; retain its displayed and ordinary action heads.
unif_rule @sigma_intro_transf $K (@Const_catd $K Terminal_cat)
  ≡ @Struct_sigma _ _ (@id Cat_cat $K0) (@Const_func $K1 Terminal_cat Terminal_obj)
  ↪ [ $K0 ≡ $K; $K1 ≡ $K ];
