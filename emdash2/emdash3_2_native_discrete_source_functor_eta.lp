/*
  Native nerve construction and laws.
  Audited source: native_discrete_source_functor_eta.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2;

// A function on functor objects, used in proofs; it takes no set/path evidence.
symbol native_path_functor_reconstruct [A : Grpd] [C : Cat]
 (F : τ (Functor (Path_cat A) C)) : τ (Functor (Path_cat A) C)
≔ @path_lift_fapp0 A C (@functor_object_function (Path_cat A) C F);

// Explicit proof-side eta/model obligation, restricted to a discrete source.
constant symbol native_path_set_reconstruction_eta [A : Grpd]
 (A0 : τ (IsSetGrpd A)) [C : Cat] (F : τ (Functor (Path_cat A) C))
 : τ (@= (Functor (Path_cat A) C) (@native_path_functor_reconstruct A C F) F);

// The former free-standing extensionality axiom is now a derived theorem.
symbol native_path_set_functor_ext [A : Grpd] (A0 : τ (IsSetGrpd A)) [C : Cat]
 (F G : τ (Functor (Path_cat A) C))
 (h : Π a : τ A, τ (@= (Obj C) (fapp0 F a) (fapp0 G a)))
 : τ (@= (Functor (Path_cat A) C) F G)
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@native_path_set_reconstruction_eta A A0 C F))
    (@eq_trans _ _ _ _
      (@eq_ap (Function_grpd A (Obj C)) (Functor (Path_cat A) C)
        (λ p, @path_lift_fapp0 A C p) _ _
        (@PiFunext A (λ _ : τ A, Obj C)
          (@functor_object_function (Path_cat A) C F)
          (@functor_object_function (Path_cat A) C G) h))
      (@native_path_set_reconstruction_eta A A0 C G));
