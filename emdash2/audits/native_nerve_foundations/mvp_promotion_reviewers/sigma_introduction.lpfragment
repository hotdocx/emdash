/* Owner-order checks for the canonical Sigma introduction and existing sections. */
require open emdash.emdash3_2_sigma_fibre_inclusion;

// The ordinary first-Hom owner and intrinsic identity-base owner agree.
assert [K : Cat] (E : τ (Catd K)) (k : τ (Obj K))
 (u v : τ (Obj (Fibre_cat E k))) ⊢
 @fapp1_func _ _ (@sigma_intro_tapp0_func K E k) u v
 ≡ @sigma_intro_transport_hom_func K E k k (@id K k) u v;

// Arbitrary base arrow and fibre input survive canonical inclusion.
assert [K : Cat] (E : τ (Catd K)) (x y : τ (Obj K))
 (p : τ (Hom K x y)) (u : τ (Obj (Fibre_cat E x))) (v : τ (Obj (Fibre_cat E y)))
 (a : τ (Hom (Fibre_cat E y) (fapp0 (@catd_transport_func K E x y p) u) v)) ⊢
 fapp0 (@sigma_intro_transport_hom_func K E x y p u v) a
 ≡ @sigma_arrow K E x y u v p a;
