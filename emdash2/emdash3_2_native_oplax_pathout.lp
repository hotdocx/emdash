/*
  Native nerve construction and laws.
  Audited source: native_oplax_pathout.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_diagram_evaluation;
require open emdash.emdash3_2_native_odd_cell_reading;
require open emdash.emdash3_2_dependent_simplex_native_dimensions;
require open emdash.emdash3_2_native_oplax_coefficient;

// Read the ordinary comparison while its codomain remains generic.
// Odd specialization then reverses the two composites by existing computation.
symbol native_lax_naturality_cell [A B : Cat] [F G : τ (Functor A B)]
 (epsilon : τ (@Transf A B F G)) [x y : τ (Obj A)] (p : τ (Hom A x y))
 : τ (Obj (Hom_cat (Hom_cat B (fapp0 F x) (fapp0 G y))
     (@comp_fapp0 B (fapp0 F x) (fapp0 G x) (fapp0 G y)
       (@fapp1_fapp0 A B G x y p) (@tapp0_fapp0 A B F G x epsilon))
     (@comp_fapp0 B (fapp0 F x) (fapp0 F y) (fapp0 G y)
       (@tapp0_fapp0 A B F G y epsilon) (@fapp1_fapp0 A B F x y p))))
≔ @tapp1_post_laxity_cell A B F G epsilon x x y p (@id A x);

symbol native_oplax_component [A B : Cat] [F G : τ (Functor A B)]
 (alpha : τ (@Transf_oplax A B F G)) (x : τ (Obj A))
 : τ (Hom B (fapp0 F x) (fapp0 G x))
≔ @tapp0_fapp0 (OddDual_cat A) (OddDual_cat B)
    (@OddDual_func A B G) (@OddDual_func A B F) x alpha;

// In the ordinary category B this has the oplax direction:
// alpha[y] o F[p] -> G[p] o alpha[x].
symbol native_oplax_comparison [A B : Cat] [F G : τ (Functor A B)]
 (alpha : τ (@Transf_oplax A B F G)) [x y : τ (Obj A)] (p : τ (Hom A x y))
 : τ (Obj (Hom_cat (Hom_cat B (fapp0 F x) (fapp0 G y))
     (@comp_fapp0 B (fapp0 F x) (fapp0 F y) (fapp0 G y)
       (@native_oplax_component A B F G alpha y) (@fapp1_fapp0 A B F x y p))
     (@comp_fapp0 B (fapp0 F x) (fapp0 G x) (fapp0 G y)
       (@fapp1_fapp0 A B G x y p) (@native_oplax_component A B F G alpha x))))
≔ @native_odd_two_cell_read B (fapp0 F x) (fapp0 G y) _ _
    (@native_lax_naturality_cell (OddDual_cat A) (OddDual_cat B)
      (@OddDual_func A B G) (@OddDual_func A B F) alpha y x p);

// Retain the actual coefficient-transport presentation of the target.
// Decoding its object preserves whole precomposition ownership; subsequent
// point application computes to (G[y],G[p] o alpha[x]).
symbol native_oplax_pathout_target [A B : Cat] [F G : τ (Functor A B)]
 (alpha : τ (@Transf_oplax A B F G)) (x : τ (Obj A))
 : τ (Functor (@PathOut_cat A x) (@PathOut_cat B (fapp0 F x)))
≔ @OddDual_func (OddDual_cat (@PathOut_cat A x)) (OddDual_cat (@PathOut_cat B (fapp0 F x)))
    (@fapp0 (Functor_oplax_cat (@PathOut_cat A x) (@PathOut_cat B (fapp0 G x)))
      (Functor_oplax_cat (@PathOut_cat A x) (@PathOut_cat B (fapp0 F x)))
      (@fapp1_fapp0 Cat_cart Cat_cart (native_oplax_diagram_coeff (@PathOut_cat A x))
        (@PathOut_cat B (fapp0 G x)) (@PathOut_cat B (fapp0 F x))
        (@PathOut_transport_func B (fapp0 F x) (fapp0 G x) (@native_oplax_component A B F G alpha x)))
      (@OddDual_func (@PathOut_cat A x) (@PathOut_cat B (fapp0 G x)) (@pathout_map_func A B G x)));

symbol native_oplax_pathout_component [A B : Cat] [F G : τ (Functor A B)]
 (alpha : τ (@Transf_oplax A B F G)) (x y : τ (Obj A)) (p : τ (Hom A x y))
 : τ (Hom (@PathOut_cat B (fapp0 F x))
     (fapp0 (@pathout_map_func A B F x) (@pathout_obj A x y p))
     (fapp0 (@native_oplax_pathout_target A B F G alpha x) (@pathout_obj A x y p)))
≔ @sigma_arrow B (@Rep_catd B (fapp0 F x)) (fapp0 F y) (fapp0 G y)
    (@fapp1_fapp0 A B F x y p)
    (@hom_precomp_along_fapp0 B B (@id_func B) (fapp0 G y) (fapp0 F x) (fapp0 G x)
      (@native_oplax_component A B F G alpha x) (@fapp1_fapp0 A B G x y p))
    (@native_oplax_component A B F G alpha y) (@native_oplax_comparison A B F G alpha x y p);

// Whole oplax lift: a structural internalization of the canonical component
// construction, preserving the original higher action rather than a supplied cell.
injective symbol native_oplax_pathout_lift [A B : Cat] [F G : τ (Functor A B)]
 (alpha : τ (@Transf_oplax A B F G)) (x : τ (Obj A))
 : τ (@Transf_oplax (@PathOut_cat A x) (@PathOut_cat B (fapp0 F x))
     (@pathout_map_func A B F x) (@native_oplax_pathout_target A B F G alpha x));

// Normal identity of the canonical oplax lift. The encoded ordinary
// mapping category distinguishes this from an identity in an unrelated carrier.
// lhs-audit: keep 5 -- actual encoded identity carrier after Odd erases its tag.
rule @native_oplax_pathout_lift $A $B $F $F
    (@id (Functor_cat (OddDual_cat $A) (OddDual_cat $B)) _) $x
 ↪ @id (Functor_oplax_cat (@PathOut_cat $A $x) (@PathOut_cat $B (fapp0 $F $x)))
     (@OddDual_func (@PathOut_cat $A $x) (@PathOut_cat $B (fapp0 $F $x)) (@pathout_map_func $A $B $F $x));

rule @tapp0_fapp0 _ _ _ _ (Struct_sigma $y $p)
    (@native_oplax_pathout_lift $A $B $F $G $alpha $x)
 ↪ @native_oplax_pathout_component $A $B $F $G $alpha $x $y $p;
