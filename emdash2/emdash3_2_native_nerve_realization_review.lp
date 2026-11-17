/*
  Native nerve construction and laws.
  Audited source: native_nerve_realization_review.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_cubical_arrow;

symbol nerve_native_arrow_value [C : Cat] (q : τ (Obj (@LaxArrow_cat C)))
  : τ (Hom C
      (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) q)
      (@fapp0 (@LaxArrow_cat C) C (@cubical_tgt_func C) q))
≔ sigma_Snd (sigma_Snd q);

// The existing one-category assembly is generalized to a default lax
// transfor. Its further naturality computation must retain native fillers.
injective symbol nerve_native_universal_transf (C : Cat)
  : τ (@Transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C));

rule @tapp0_fapp0 _ _ _ _ $q (@nerve_native_universal_transf $C)
  ↪ @nerve_native_arrow_value $C $q;

// Pre/right off-diagonal action: the target's stored arrow after source action.
symbol nerve_native_right_hom_func [C : Cat]
  (q r : τ (Obj (@LaxArrow_cat C)))
  : τ (Functor (Hom_cat (@LaxArrow_cat C) q r)
      (Hom_cat C
        (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) q)
        (@fapp0 (@LaxArrow_cat C) C (@cubical_tgt_func C) r)))
≔ @comp_cat_fapp0 (Hom_cat (@LaxArrow_cat C) q r)
    (Hom_cat C
      (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) q)
      (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) r))
    (Hom_cat C
      (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) q)
      (@fapp0 (@LaxArrow_cat C) C (@cubical_tgt_func C) r))
    (@hom_postcomp_func C C (@id_func C)
      (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) q)
      (@fapp0 (@LaxArrow_cat C) C (@cubical_src_func C) r)
      (@fapp0 (@LaxArrow_cat C) C (@cubical_tgt_func C) r)
      (@nerve_native_arrow_value C r))
    (@fapp1_func (@LaxArrow_cat C) C (@cubical_src_func C) q r);

rule @tapp1_func _ _ _ _ $q $r (@nerve_native_universal_transf $C)
  ↪ @nerve_native_right_hom_func $C $q $r;

rule @tapp1_fapp0 _ _ _ _ $q $r (@nerve_native_universal_transf $C) $p
  ↪ @fapp0 _ _ (@nerve_native_right_hom_func $C $q $r) $p;

// Typed identity view of the existing postcomposition/image comparison.
// Generic F remains visible while this body is checked. Instantiation may
// compute F[h] first; no new comparison rule or equality argument is needed.
protected symbol nerve_postcomp_cell_view [A B : Cat]
  (F : τ (Functor B A)) (w : τ (Obj A))
  [x y : τ (Obj B)] (h : τ (Hom B x y))
  (g : τ (Hom A w (@fapp0 B A F x)))
  (z : τ (Hom A w (@fapp0 B A F y)))
  (alpha : τ (Hom (Hom_cat A w (@fapp0 B A F y))
    (@hom_precomp_along_fapp0 A A (@id_func A)
      (@fapp0 B A F y) w (@fapp0 B A F x) g (@fapp1_fapp0 B A F x y h)) z))
  : τ (Hom (Hom_cat A w (@fapp0 B A F y))
      (@hom_postcomp_fapp0 A B F w x y h g) z)
≔ alpha;

// Canonical native-square projection of the already extracted post cell.
// Nested Sigma constructors are the actual native edge/square introductions.
// The original alpha is data of p; no independent comparison is postulated.
// lhs-audit: keep 1 -- the normalized total-opposite source fixes the
// underlying category of the erased identity at the represented input.
rule @fdapp1_int_cell (CoAbove2_cat (Op_cat $S)) _ _
    (@tapp1_at_transf _ _ _ _
      (Struct_sigma $x (Struct_sigma $y $u))
      (@nerve_native_universal_transf $C))
    (Struct_sigma $x (Struct_sigma $y $u))
    (Struct_sigma $x1 (Struct_sigma $y1 $v))
    (Struct_sigma $a (Struct_sigma $b $alpha))
    (@id $S (Struct_sigma $x (Struct_sigma $y $u)))
  ↪ @nerve_postcomp_cell_view $C (@LaxArrow_cat $C)
      (@cubical_tgt_func $C) $x
      (@lax_edge $C $x $y $u) (@lax_edge $C $x1 $y1 $v)
      (@lax_square $C $x $x1 $y $y1 $u $v $a $b $alpha) $u
      (@hom_precomp_along_fapp0 $C $C (@id_func $C) $y1 $x $x1 $a $v)
      $alpha;

// Normal unit of this native universal projection, at the whole cell owner.
// lhs-audit: keep 1 -- normalized total-dual source and erased identity carrier.
rule @fdapp1_comma_projection_transf (CoAbove2_cat (Op_cat $S)) _ _
    (@tapp1_at_transf _ _ _ _ $q (@nerve_native_universal_transf $C))
    (@fdapp1_int_transfd _ _ _
      (@tapp1_at_transf _ _ _ _ $q (@nerve_native_universal_transf $C)))
    $r $r (@id $S $r)
  ↪ @id (Functor_cat (Hom_cat (@LaxArrow_cat $C) $q $r)
      (Hom_cat $C
        (@fapp0 (@LaxArrow_cat $C) $C (@cubical_src_func $C) $q)
        (@fapp0 (@LaxArrow_cat $C) $C (@cubical_tgt_func $C) $r)))
      (@nerve_native_right_hom_func $C $q $r);

// Capped-first projection of the same whole unit, not arbitrary strict naturality.
// lhs-audit: keep 1 -- the same normalized total-dual identity discriminator.
rule @fdapp1_int_cell (CoAbove2_cat (Op_cat $S)) _ _
    (@tapp1_at_transf _ _ _ _ $q (@nerve_native_universal_transf $C))
    $r $r (@id $S $r) $f
  ↪ @id
      (Hom_cat $C
        (@fapp0 (@LaxArrow_cat $C) $C (@cubical_src_func $C) $q)
        (@fapp0 (@LaxArrow_cat $C) $C (@cubical_tgt_func $C) $r))
      (@fapp0 _ _ (@nerve_native_right_hom_func $C $q $r) $f);

/* Selected structural native negative-index interface.
   The whole source and target are the existing Homd/total-family owners.
   No comparison, equation or independent laxity witness is an input. */
symbol nerve_native_index_source [C : Cat]
 (q r : τ (Obj (@LaxArrow_cat C))) (t : τ (Hom (@LaxArrow_cat C) q r))
 : τ (Catd (TotalOp_cat (Hom_cat (@LaxArrow_cat C) q r)))
≔ @native_uncurry_source (@LaxArrow_cat C)
    (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) q)
    q r (@id (@LaxArrow_cat C) q) t;

symbol nerve_native_index_target [C : Cat]
 (q r : τ (Obj (@LaxArrow_cat C))) (t : τ (Hom (@LaxArrow_cat C) q r))
 : τ (Catd (TotalOp_cat (Hom_cat (@LaxArrow_cat C) q r)))
≔ @native_uncurry_target (@LaxArrow_cat C)
    (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) q)
    (@hom_ C (@LaxArrow_cat C) (@cubical_tgt_func C) (fapp0 (@cubical_src_func C) q))
    (@tapp1_at_transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C)
      q (@nerve_native_universal_transf C)) q r (@id (@LaxArrow_cat C) q) t;

// This is a declared whole constructor, not a derived theorem from Sigma beta.
// Its h-component is the total dual of δ |-> R[δ] o alpha_h.
injective symbol nerve_native_negative_index [C : Cat]
 (q r : τ (Obj (@LaxArrow_cat C))) (t : τ (Hom (@LaxArrow_cat C) q r))
 : τ (@Functord (TotalOp_cat (Hom_cat (@LaxArrow_cat C) q r))
    (@nerve_native_index_source C q r t) (@nerve_native_index_target C q r t));

/* Whole intrinsic Hom action of the native universal transformation at
   a visible square and the represented identity source. The actual square
   filler is postcomposed with the source-projection Hom action. */

symbol native_universal_square_hom_func [C : Cat]
 (x y x1 y1 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
 (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
 (alpha : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b)))
 (t : τ (Hom (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v)))
 : τ (Functor
   (Hom_cat (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v))
     (@lax_square C x x1 y y1 u v a b alpha) t)
   (Hom_cat (Hom_cat C x y1)
     (@hom_postcomp_fapp0 C (@LaxArrow_cat C) (@cubical_tgt_func C) x
       (@lax_edge C x y u) (@lax_edge C x1 y1 v)
       (@lax_square C x x1 y y1 u v a b alpha) u)
     (fapp0 (@nerve_native_right_hom_func C (@lax_edge C x y u) (@lax_edge C x1 y1 v)) t)))
≔ let J : Cat ≔ Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v) in
  let D : Cat ≔ Hom_cat C x y1 in
  let R : τ (Functor J D) ≔
    @nerve_native_right_hom_func C (@lax_edge C x y u) (@lax_edge C x1 y1 v) in
  let p : τ (Obj J) ≔ @lax_square C x x1 y y1 u v a b alpha in
  let l : τ (Obj D) ≔ @hom_postcomp_fapp0 C (@LaxArrow_cat C) (@cubical_tgt_func C) x
    (@lax_edge C x y u) (@lax_edge C x1 y1 v) p u in
  let cell : τ (Hom D l (fapp0 R p)) ≔
    @nerve_postcomp_cell_view C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v) p u (fapp0 R p) alpha in
  @comp_cat_fapp0 (Hom_cat J p t) (Hom_cat D (fapp0 R p) (fapp0 R t))
    (Hom_cat D l (fapp0 R t))
    (@hom_precomp_along_func D D (@id_func D) (fapp0 R t) l (fapp0 R p) cell)
    (@fapp1_func J D R p t);

// Admit that defined whole map at the original intrinsic-action type.
symbol native_universal_square_hom_actual [C : Cat]
 (x y x1 y1 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
 (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
 (alpha : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b)))
 (t : τ (Hom (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v)))
 : τ (Functor
   (fapp0 (@homd_ (@LaxArrow_cat C)
     (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) (@lax_edge C x y u))
     (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) (@lax_edge C x y u))
     (@id_funcd (@LaxArrow_cat C) (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) (@lax_edge C x y u)))
     (@lax_edge C x y u) (@id (@LaxArrow_cat C) (@lax_edge C x y u))
     (@lax_edge C x1 y1 v) t) (@lax_square C x x1 y y1 u v a b alpha))
   (fapp0 (@homd_ (@LaxArrow_cat C)
     (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) (@lax_edge C x y u))
     (@hom_ C (@LaxArrow_cat C) (@cubical_tgt_func C) x)
     (@tapp1_at_transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C)
       (@lax_edge C x y u) (nerve_native_universal_transf C))
     (@lax_edge C x y u) u (@lax_edge C x1 y1 v) t)
     (@lax_square C x x1 y y1 u v a b alpha)))
≔ @native_universal_square_hom_func C x y x1 y1 u v a b alpha t;

// Component of the declared whole negative-index map at a visible square.
// The target t and its complete Hom action remain variable.
rule @tapp0_fapp0 _ Cat_cart _ _
    (Struct_sigma $a (Struct_sigma $b $alpha))
    (@nerve_native_negative_index $C (Struct_sigma $x (Struct_sigma $y $u))
      (Struct_sigma $x1 (Struct_sigma $y1 $v)) $t)
  ↪ @TotalOp_func
      (TotalOp_cat (@Fibre_cat _
        (@nerve_native_index_source $C (@lax_edge $C $x $y $u) (@lax_edge $C $x1 $y1 $v) $t)
        (@lax_square $C $x $x1 $y $y1 $u $v $a $b $alpha)))
      (TotalOp_cat (@Fibre_cat _
        (@nerve_native_index_target $C (@lax_edge $C $x $y $u) (@lax_edge $C $x1 $y1 $v) $t)
        (@lax_square $C $x $x1 $y $y1 $u $v $a $b $alpha)))
      (@native_universal_square_hom_actual $C $x $y $x1 $y1 $u $v $a $b $alpha $t);

// The existing whole inverse presentation, typed before native specialization.
// U is the actual displayed map being converted, not an equality or supplied
// laxity witness. The native consumer supplies its declared structural U_t.
symbol native_index_from_uncurry_map [K : Cat] [E D : τ (Catd K)]
 (FF : τ (Functord E D)) (x y : τ (Obj K))
 (u : τ (Obj (Fibre_cat E x))) (v : τ (Obj (Fibre_cat E y)))
 (U : τ (@Functord (TotalOp_cat (Hom_cat K x y))
    (@native_uncurry_source K E x y u v) (@native_uncurry_target K E D FF x y u v)))
 : τ (Obj (Hom_cat (Homd_index_cat (Hom_cat K x y))
    (fapp0 (@homd_id_tgt_func K E x u y) v)
    (fapp0 (@homd_ff_tgt_func K E D FF x u y) v)))
≔ @fapp1_fapp0 (Catd_cat (TotalOp_cat (Hom_cat K x y)))
    (CoAbove2_cat (Homd_index_cat (Hom_cat K x y)))
    (Homd_index_from_total_family_func (Hom_cat K x y))
    (@native_uncurry_source K E x y u v) (@native_uncurry_target K E D FF x y u v) U;

// Return the whole map through the existing index/total-family presentation.
symbol nerve_native_intrinsic_index [C : Cat]
 (q r : τ (Obj (@LaxArrow_cat C))) (t : τ (Hom (@LaxArrow_cat C) q r))
 : τ (Obj (Hom_cat (Homd_index_cat (Hom_cat (@LaxArrow_cat C) q r))
    (fapp0 (@homd_id_tgt_func (@LaxArrow_cat C)
      (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) q)
      q (@id (@LaxArrow_cat C) q) r) t)
    (fapp0 (@homd_ff_tgt_func (@LaxArrow_cat C)
      (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) q)
      (@hom_ C (@LaxArrow_cat C) (@cubical_tgt_func C) (fapp0 (@cubical_src_func C) q))
      (@tapp1_at_transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C)
        q (@nerve_native_universal_transf C)) q (@id (@LaxArrow_cat C) q) r) t)))
≔ @native_index_from_uncurry_map (@LaxArrow_cat C)
    (@hom_ (@LaxArrow_cat C) (@LaxArrow_cat C) (@id_func (@LaxArrow_cat C)) q)
    (@hom_ C (@LaxArrow_cat C) (@cubical_tgt_func C) (fapp0 (@cubical_src_func C) q))
    (@tapp1_at_transf (@LaxArrow_cat C) C (@cubical_src_func C) (@cubical_tgt_func C)
      q (@nerve_native_universal_transf C)) q r (@id (@LaxArrow_cat C) q) t
    (@nerve_native_negative_index C q r t);

// The actual native intrinsic index selects this structural whole operation.
// lhs-audit: keep 1 -- actual total-dual source and its erased identity tag.
rule @fdapp1_int_presheaf_arrow (CoAbove2_cat (Op_cat $S)) _ _
    (@tapp1_at_transf _ _ _ _ $q (@nerve_native_universal_transf $C))
    $q (@id $S $q) $r $t
  ↪ @nerve_native_intrinsic_index $C $q $r $t;

// Projection-order companions of the declared whole negative index above.
// An early generic fold may already have selected either lower owner.
// These clauses use the same component, with no independent cell data.
// lhs-audit: keep 1 -- total-dual native source and its erased identity carrier.
rule @fdapp1_int_hom_func (CoAbove2_cat (Op_cat $S)) _ _
    (@tapp1_at_transf _ _ _ _
      (Struct_sigma $x (Struct_sigma $y $u)) (@nerve_native_universal_transf $C))
    (Struct_sigma $x (Struct_sigma $y $u))
    (Struct_sigma $x1 (Struct_sigma $y1 $v))
    (Struct_sigma $a (Struct_sigma $b $alpha))
    (@id $S (Struct_sigma $x (Struct_sigma $y $u))) $t
  ↪ @native_universal_square_hom_actual $C $x $y $x1 $y1 $u $v $a $b $alpha $t;

// lhs-audit: keep 1 -- identical source guard for capped-first projection.
rule @fdapp1_int_hom_fapp0 (CoAbove2_cat (Op_cat $S)) _ _
    (@tapp1_at_transf _ _ _ _
      (Struct_sigma $x (Struct_sigma $y $u)) (@nerve_native_universal_transf $C))
    (Struct_sigma $x (Struct_sigma $y $u))
    (Struct_sigma $x1 (Struct_sigma $y1 $v))
    (Struct_sigma $a (Struct_sigma $b $alpha))
    (@id $S (Struct_sigma $x (Struct_sigma $y $u))) $t $delta
  ↪ @fapp0 _ _ (@native_universal_square_hom_actual $C $x $y $x1 $y1 $u $v $a $b $alpha $t) $delta;

/* Original independent square observations at their semantic owner.
   Protected typed views stay protected; native-arrow eta is not imported. */


/* Actual native filler retention at one explicitly fixed carrier. */
assert [C : Cat]
 (x y x1 y1 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
 (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
 (alpha beta : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b))) ⊢
 fapp0 (@tapp0_fapp0 (TotalOp_cat (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v))) Cat_cart
    (@nerve_native_index_source C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha))
    (@nerve_native_index_target C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha))
    (@lax_square C x x1 y y1 u v a b alpha)
    (@nerve_native_negative_index C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha)))
    (@id (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v)) (@lax_square C x x1 y y1 u v a b alpha))
 : τ (Hom (Hom_cat C x y1)
    (@hom_postcomp_fapp0 C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha) u)
    (fapp0 (@nerve_native_right_hom_func C (@lax_edge C x y u) (@lax_edge C x1 y1 v))
      (@lax_square C x x1 y y1 u v a b alpha)));

assert [C : Cat]
 (x y x1 y1 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
 (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
 (alpha beta : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b))) ⊢
 @nerve_postcomp_cell_view C (@LaxArrow_cat C) (@cubical_tgt_func C) x
    (@lax_edge C x y u) (@lax_edge C x1 y1 v)
    (@lax_square C x x1 y y1 u v a b alpha) u
    (@hom_precomp_along_fapp0 C C (@id_func C) y1 x x1 a v) beta
 : τ (Hom (Hom_cat C x y1)
    (@hom_postcomp_fapp0 C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha) u)
    (fapp0 (@nerve_native_right_hom_func C (@lax_edge C x y u) (@lax_edge C x1 y1 v))
      (@lax_square C x x1 y y1 u v a b alpha)));

assertnot [C : Cat]
 (x y x1 y1 : τ (Obj C)) (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
 (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
 (alpha beta : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b))) ⊢
 @eq_refl (Hom (Hom_cat C x y1)
    (@hom_postcomp_fapp0 C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha) u)
    (fapp0 (@nerve_native_right_hom_func C (@lax_edge C x y u) (@lax_edge C x1 y1 v))
      (@lax_square C x x1 y y1 u v a b alpha))) (fapp0 (@tapp0_fapp0 (TotalOp_cat (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v))) Cat_cart
    (@nerve_native_index_source C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha))
    (@nerve_native_index_target C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha))
    (@lax_square C x x1 y y1 u v a b alpha)
    (@nerve_native_negative_index C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha)))
    (@id (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v)) (@lax_square C x x1 y y1 u v a b alpha)))
 : τ (@= (Hom (Hom_cat C x y1)
    (@hom_postcomp_fapp0 C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha) u)
    (fapp0 (@nerve_native_right_hom_func C (@lax_edge C x y u) (@lax_edge C x1 y1 v))
      (@lax_square C x x1 y y1 u v a b alpha))) (fapp0 (@tapp0_fapp0 (TotalOp_cat (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v))) Cat_cart
    (@nerve_native_index_source C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha))
    (@nerve_native_index_target C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha))
    (@lax_square C x x1 y y1 u v a b alpha)
    (@nerve_native_negative_index C (@lax_edge C x y u) (@lax_edge C x1 y1 v) (@lax_square C x x1 y y1 u v a b alpha)))
    (@id (Hom_cat (@LaxArrow_cat C) (@lax_edge C x y u) (@lax_edge C x1 y1 v)) (@lax_square C x x1 y y1 u v a b alpha))) (@nerve_postcomp_cell_view C (@LaxArrow_cat C) (@cubical_tgt_func C) x
    (@lax_edge C x y u) (@lax_edge C x1 y1 v)
    (@lax_square C x x1 y y1 u v a b alpha) u
    (@hom_precomp_along_fapp0 C C (@id_func C) y1 x x1 a v) beta));

// Recover the actual directed filler through the intrinsic extraction ladder.
assert [C : Cat] [x x1 y y1 : τ (Obj C)]
  (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
  (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
  (alpha : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b))) ⊢
  @tapp1_post_laxity_cell (@LaxArrow_cat C) C
    (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C)
    (@lax_edge C x y u) (@lax_edge C x y u) (@lax_edge C x1 y1 v)
    (@lax_square C x x1 y y1 u v a b alpha)
    (@id (@LaxArrow_cat C) (@lax_edge C x y u))
  ≡ @nerve_postcomp_cell_view C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v)
      (@lax_square C x x1 y y1 u v a b alpha) u
      (@hom_precomp_along_fapp0 C C (@id_func C) y1 x x1 a v) alpha;

// Actual native identity, including the normalized total-dual identity route.
assert [C : Cat] [x y : τ (Obj C)] (u : τ (Hom C x y)) ⊢
  @tapp1_post_laxity_cell (@LaxArrow_cat C) C
    (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C)
    (@lax_edge C x y u) (@lax_edge C x y u) (@lax_edge C x y u)
    (@id (@LaxArrow_cat C) (@lax_edge C x y u))
    (@id (@LaxArrow_cat C) (@lax_edge C x y u))
  ≡ @nerve_postcomp_cell_view C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x y u)
      (@id (@LaxArrow_cat C) (@lax_edge C x y u)) u u
      (@id (Hom_cat C x y) u);

// Same typed transport boundary on both sides: only the filler changes.
assertnot [C : Cat] [x x1 y y1 : τ (Obj C)]
  (u : τ (Hom C x y)) (v : τ (Hom C x1 y1))
  (a : τ (Hom C x x1)) (b : τ (Hom C y y1))
  (alpha beta : τ (Obj (@homdc_square_fibre C x x1 y y1 u v a b))) ⊢
  @tapp1_post_laxity_cell (@LaxArrow_cat C) C
    (@cubical_src_func C) (@cubical_tgt_func C) (nerve_native_universal_transf C)
    (@lax_edge C x y u) (@lax_edge C x y u) (@lax_edge C x1 y1 v)
    (@lax_square C x x1 y y1 u v a b alpha)
    (@id (@LaxArrow_cat C) (@lax_edge C x y u))
  ≡ @nerve_postcomp_cell_view C (@LaxArrow_cat C) (@cubical_tgt_func C) x
      (@lax_edge C x y u) (@lax_edge C x1 y1 v)
      (@lax_square C x x1 y y1 u v a b alpha) u
      (@hom_precomp_along_fapp0 C C (@id_func C) y1 x x1 a v) beta;
