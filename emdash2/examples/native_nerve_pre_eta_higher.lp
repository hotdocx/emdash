/* Independent PathOut-cone higher action; no native-arrow eta import. */
require open emdash.emdash3_2;

injective symbol native_hom_section_transf [K C : Cat]
 (F : τ (Functor K C)) (c : τ (Obj C))
 (s : τ (Obj (@Pi_cat K (@hom_ C K F c))))
 : τ (@Transf K C (@Const_func K C c) F);

rule @tapp0_fapp0 _ _ _ _ $k (@native_hom_section_transf $K $C $F $c $s)
  ↪ @piapp0 $K (@hom_ $C $K $F $c) $s $k;

// Whole internal action: weaken the original section along the represented
// source. Its newly exposed index retains the full base-arrow action of s.
rule @tapp1_at_transf _ _ _ _ $q (@native_hom_section_transf $K $C $F $c $s)
  ↪ @section_weaken_funcd $K (@hom_ $K $K (@id_func $K) $q)
      (@hom_ $C $K $F $c) $s;

// The same pre/right action when its ordinary Hom rung is selected first.
// The source functor is constant, so this leg is constant in the base arrow;
// the original section still owns the noninvertible post/left action.
rule @tapp1_func _ _ _ _ $q $r (@native_hom_section_transf $K $C $F $c $s)
  ↪ @Const_func (Hom_cat $K $q $r) (Hom_cat $C $c (@fapp0 $K $C $F $r))
      (@piapp0 $K (@hom_ $C $K $F $c) $s $r);

rule @tapp1_fapp0 _ _ _ _ _ $r (@native_hom_section_transf $K $C $F $c $s) _
  ↪ @piapp0 $K (@hom_ $C $K $F $c) $s $r;

// Canonical lax cone over the full outgoing-path category. Its section is
// the actual second projection of the representable Sigma, at every Hom.
symbol native_pathout_cone [C : Cat] (c : τ (Obj C))
 : τ (@Transf (@PathOut_cat C c) C
   (@Const_func (@PathOut_cat C c) C c)
   (@Sigma_proj1_func C (@Rep_catd C c)))
≔ @native_hom_section_transf (@PathOut_cat C c) C
   (@Sigma_proj1_func C (@Rep_catd C c)) c
   (@sigma_functord_sec C (@Rep_catd C c) (@Rep_catd C c)
     (@id_funcd C (@Rep_catd C c)));

// Actual whole internal action: the constant-source cone ignores the new
// represented-fibre variable through the strict terminal map.
symbol native_cone_displayed_map [C : Cat] (c : τ (Obj C))
 (q : τ (Obj (@PathOut_cat C c)))
 : τ (@Functord (@PathOut_cat C c)
   (@hom_ (@PathOut_cat C c) (@PathOut_cat C c) (@id_func (@PathOut_cat C c)) q)
   (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c))
≔ @tapp1_at_transf (@PathOut_cat C c) C
   (@Const_func (@PathOut_cat C c) C c)
   (@Sigma_proj1_func C (@Rep_catd C c)) q (@native_pathout_cone C c);

symbol native_cone_index_reference [C : Cat]
 (c y z : τ (Obj C)) (u : τ (Hom C c y)) (v : τ (Hom C c z))
 (t : τ (Hom (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
 : τ (@Functord
   (TotalOp_cat (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
   (@native_uncurry_source (@PathOut_cat C c)
     (@hom_ (@PathOut_cat C c) (@PathOut_cat C c) (@id_func (@PathOut_cat C c)) (@pathout_obj C c y u))
     (@pathout_obj C c y u) (@pathout_obj C c z v)
     (@id (@PathOut_cat C c) (@pathout_obj C c y u)) t)
   (@TotalOp_catd
     (Op_cat (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
     (@homd_ (@PathOut_cat C c)
       (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c)
       (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c)
       (@id_funcd (@PathOut_cat C c)
         (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c))
       (@pathout_obj C c y u) u (@pathout_obj C c z v) v)))
≔ let K : Cat ≔ @PathOut_cat C c in
  let q : τ (Obj K) ≔ @pathout_obj C c y u in
  let r : τ (Obj K) ≔ @pathout_obj C c z v in
  let E : τ (Catd K) ≔ @hom_ C K (@Sigma_proj1_func C (@Rep_catd C c)) c in
  let s : τ (Obj (@Pi_cat K E)) ≔
    @sigma_functord_sec C (@Rep_catd C c) (@Rep_catd C c) (@id_funcd C (@Rep_catd C c)) in
  let J : Cat ≔ Hom_cat K q r in
  let R : τ (Catd (TotalOp_cat J)) ≔
    @native_uncurry_source K (@hom_ K K (@id_func K) q) q r (@id K q) t in
  let T : τ (Catd (TotalOp_cat J)) ≔
    @TotalOp_catd (Op_cat J) (@homd_ K E E (@id_funcd K E) q u r v) in
  @comp_catd_fapp0 (TotalOp_cat J) R (@Const_catd (TotalOp_cat J) Terminal_cat) T
    (@piapp1_func K E s q r)
    (@strict_transfor (TotalOp_cat J) Cat_cart R (@Const_catd (TotalOp_cat J) Terminal_cat)
      (@Terminal_cart_funcd (TotalOp_cat J) R));

// Admit the reference at the exact native intrinsic-index target, with
// all index variables still internal to these existing whole families.
symbol native_cone_index_actual [C : Cat]
 (c y z : τ (Obj C)) (u : τ (Hom C c y)) (v : τ (Hom C c z))
 (t : τ (Hom (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
 : τ (@Functord
   (TotalOp_cat (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
   (@native_uncurry_source (@PathOut_cat C c)
     (@hom_ (@PathOut_cat C c) (@PathOut_cat C c) (@id_func (@PathOut_cat C c)) (@pathout_obj C c y u))
     (@pathout_obj C c y u) (@pathout_obj C c z v)
     (@id (@PathOut_cat C c) (@pathout_obj C c y u)) t)
   (@native_uncurry_target (@PathOut_cat C c)
     (@hom_ (@PathOut_cat C c) (@PathOut_cat C c) (@id_func (@PathOut_cat C c)) (@pathout_obj C c y u))
     (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c)
     (@native_cone_displayed_map C c (@pathout_obj C c y u))
     (@pathout_obj C c y u) (@pathout_obj C c z v)
     (@id (@PathOut_cat C c) (@pathout_obj C c y u)) t))
≔ @native_cone_index_reference C c y z u v t;

// A whole base-arrow observation of the index map. Its source is the
// actual negative Sigma-Hom total of PathOut, with A and Omega unrestricted.
assert [C : Cat] (c y z : τ (Obj C))
 (u : τ (Hom C c y)) (v : τ (Hom C c z))
 (p q : τ (Obj (TotalOp_cat (Hom_cat C y z))))
 (alpha : τ (Obj (Fibre_cat (@native_uncurry_source C (@Rep_catd C c) y z u v) p)))
 (beta : τ (Obj (Fibre_cat (@native_uncurry_source C (@Rep_catd C c) y z u v) q)))
 (A : τ (Hom (TotalOp_cat (Hom_cat C y z)) p q))
 (Omega : τ (Hom (Fibre_cat (@native_uncurry_source C (@Rep_catd C c) y z u v) q)
   (fapp0 (@catd_transport_func _ (@native_uncurry_source C (@Rep_catd C c) y z u v) p q A) alpha) beta)) ⊢
 @fdapp1_int_cell _ _ _
   (@native_cone_index_actual C c y z u v (Struct_sigma p alpha))
   (Struct_sigma p alpha) (Struct_sigma q beta)
   (@sigma_arrow _ (@native_uncurry_source C (@Rep_catd C c) y z u v) p q alpha beta A Omega)
   (@id (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v))
     (Struct_sigma p alpha))
 ≡ @piapp1_fapp0
   (TotalOp_cat (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
   (@TotalOp_catd
     (Op_cat (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v)))
     (@homd_ (@PathOut_cat C c)
       (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c)
       (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c)
       (@id_funcd (@PathOut_cat C c)
         (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c))
       (@pathout_obj C c y u) u (@pathout_obj C c z v) v))
   (@piapp1_func (@PathOut_cat C c)
     (@hom_ C (@PathOut_cat C c) (@Sigma_proj1_func C (@Rep_catd C c)) c)
     (@sigma_functord_sec C (@Rep_catd C c) (@Rep_catd C c) (@id_funcd C (@Rep_catd C c)))
     (@pathout_obj C c y u) (@pathout_obj C c z v))
   (Struct_sigma p alpha) (Struct_sigma q beta)
   (@sigma_arrow _ (@native_uncurry_source C (@Rep_catd C c) y z u v) p q alpha beta A Omega);

// Preserve the original independently typed action and its exact normalization query.

flag "print_implicits" off;
flag "print_domains" off;
compute λ C : Cat,
 λ c : τ (Obj C),
 λ y : τ (Obj C),
 λ z : τ (Obj C),
 λ u : τ (Hom C c y),
 λ v : τ (Hom C c z),
 λ p : τ (Obj (TotalOp_cat (Hom_cat C y z))),
 λ q : τ (Obj (TotalOp_cat (Hom_cat C y z))),
 λ alpha : τ (Obj (Fibre_cat (@native_uncurry_source C (@Rep_catd C c) y z u v) p)),
 λ beta : τ (Obj (Fibre_cat (@native_uncurry_source C (@Rep_catd C c) y z u v) q)),
 λ A : τ (Hom (TotalOp_cat (Hom_cat C y z)) p q),
 λ Omega : τ (Hom (Fibre_cat (@native_uncurry_source C (@Rep_catd C c) y z u v) q)
   (fapp0 (@catd_transport_func _ (@native_uncurry_source C (@Rep_catd C c) y z u v) p q A) alpha) beta),
 @fdapp1_int_cell _ _ _
   (@native_cone_index_actual C c y z u v (Struct_sigma p alpha))
   (Struct_sigma p alpha) (Struct_sigma q beta)
   (@sigma_arrow _ (@native_uncurry_source C (@Rep_catd C c) y z u v) p q alpha beta A Omega)
   (@id (Hom_cat (@PathOut_cat C c) (@pathout_obj C c y u) (@pathout_obj C c z v))
     (Struct_sigma p alpha));
