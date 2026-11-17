require open emdash.emdash3_2;

// Explicit projection carriers keep inference separate from the comparison.
symbol probe_explicit_product_snd [X A B : Cat]
 (H : τ (Functor X (Product_cat A B))) (x : τ (Obj X)) : τ (Obj B)
≔ @sigma_Snd (Obj A) (λ _ : τ (Obj A), Obj B)
    (@fapp0 X (Product_cat A B) H x);

assert [X Y A B : Cat] (G : τ (Functor Y (Product_cat A B))) (F : τ (Functor X Y)) (x : τ (Obj X)) ⊢ @eq_refl (Obj B) (@fapp0 X B (@sigma_Snd (Functor X A) (λ _ : τ (Functor X A), Functor X B) (@comp_cat_fapp0 X Y (Product_cat A B) G F)) x)
 : τ (@= (Obj B) (@fapp0 X B (@sigma_Snd (Functor X A) (λ _ : τ (Functor X A), Functor X B) (@comp_cat_fapp0 X Y (Product_cat A B) G F)) x) (@fapp0 Y B (@sigma_Snd (Functor Y A) (λ _ : τ (Functor Y A), Functor Y B) G) (@fapp0 X Y F x)));

assertnot [X Y A B : Cat] (G : τ (Functor Y (Product_cat A B))) (F : τ (Functor X Y)) (x : τ (Obj X)) ⊢ (@fapp0 X B (@sigma_Snd (Functor X A) (λ _ : τ (Functor X A), Functor X B) (@comp_cat_fapp0 X Y (Product_cat A B) G F)) x) ≡ (@fapp0 Y B (@sigma_Snd (Functor Y A) (λ _ : τ (Functor Y A), Functor Y B) G) (@fapp0 X Y F x));

assertnot [X Y A B : Cat] (G : τ (Functor Y (Product_cat A B))) (F F0 : τ (Functor X Y)) (x : τ (Obj X)) ⊢ @eq_refl (Obj B) (@fapp0 X B (@sigma_Snd (Functor X A) (λ _ : τ (Functor X A), Functor X B) (@comp_cat_fapp0 X Y (Product_cat A B) G F)) x)
 : τ (@= (Obj B) (@fapp0 X B (@sigma_Snd (Functor X A) (λ _ : τ (Functor X A), Functor X B) (@comp_cat_fapp0 X Y (Product_cat A B) G F)) x) (@fapp0 Y B (@sigma_Snd (Functor Y A) (λ _ : τ (Functor Y A), Functor Y B) G) (@fapp0 X Y F0 x)));

flag "print_implicits" off;
flag "print_domains" off;
compute λ X : Cat, λ Y : Cat, λ A : Cat, λ B : Cat, λ G : τ (Functor Y (Product_cat A B)), λ F : τ (Functor X Y), λ x : τ (Obj X), @fapp0 X B (@sigma_Snd (Functor X A) (λ _ : τ (Functor X A), Functor X B) (@comp_cat_fapp0 X Y (Product_cat A B) G F)) x;
compute λ X : Cat, λ Y : Cat, λ A : Cat, λ B : Cat, λ G : τ (Functor Y (Product_cat A B)), λ F : τ (Functor X Y), λ x : τ (Obj X), @probe_explicit_product_snd X A B (@comp_cat_fapp0 X Y (Product_cat A B) G F) x;



// A real Sigma map from the identity functor seen as a constant-family
// section: the resulting product-valued composite has right coordinate x.
symbol probe_sigma_diagonal (K : Cat) : τ (Functor K (Product_cat K K))
≔ @comp_cat_fapp0 K (@Sigma_cat K (@Const_catd K Terminal_cat)) (Product_cat K K)
    (@sigma_map_func K (@Const_catd K Terminal_cat) (@Const_catd K K) (@id_func K))
    (@section_total_func K (@Const_catd K Terminal_cat) (@Const_func K Terminal_cat Terminal_obj));

assert [K : Cat] (x : τ (Obj K)) ⊢
 @eq_refl (Obj K)
   (@fapp0 K K (@sigma_Snd (Functor K K) (λ _ : τ (Functor K K), Functor K K) (@probe_sigma_diagonal K)) x)
 : τ (@= (Obj K)
   (@fapp0 K K (@sigma_Snd (Functor K K) (λ _ : τ (Functor K K), Functor K K) (@probe_sigma_diagonal K)) x) x);

assertnot [K : Cat] (x y : τ (Obj K)) ⊢
 @eq_refl (Obj K)
   (@fapp0 K K (@sigma_Snd (Functor K K) (λ _ : τ (Functor K K), Functor K K) (@probe_sigma_diagonal K)) x)
 : τ (@= (Obj K)
   (@fapp0 K K (@sigma_Snd (Functor K K) (λ _ : τ (Functor K K), Functor K K) (@probe_sigma_diagonal K)) x) y);

compute λ K : Cat, λ x : τ (Obj K),
 @fapp0 K K (@sigma_Snd (Functor K K) (λ _ : τ (Functor K K), Functor K K) (@probe_sigma_diagonal K)) x;
