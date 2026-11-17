/*
  Native nerve construction and laws.
  Audited source: native_augmented_coefficient_naturality.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_coefficient_strict_hom_paths;

symbol native_augmented_coefficient_hom_naturality (A B : Cat) (p n : τ Nat_grpd)
 (f : τ (FaceCode p n))
 : τ (@= (Functor (Functor_cart_cat A B)
      (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
    (@comp_cat_fapp0 (Functor_cart_cat A B)
      (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n))
      (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
      (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
        (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n) (native_augmented_simplex_cat B p)
        (native_augmented_simplex_face_func B p n f))
      (native_augmented_level_map_func n A B))
    (@comp_cat_fapp0 (Functor_cart_cat A B)
      (Functor_cart_cat (native_augmented_simplex_cat A p) (native_augmented_simplex_cat B p))
      (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
      (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
        (native_augmented_simplex_cat B p) (native_augmented_simplex_cat A n) (native_augmented_simplex_cat A p)
        (native_augmented_simplex_face_func A p n f))
      (native_augmented_level_map_func p A B)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@eq_ap (Functor (native_augmented_simplex_cat B n) (native_augmented_simplex_cat B p))
      (Functor (Functor_cart_cat A B) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
      (λ V, @comp_cat_fapp0 (Functor_cart_cat A B)
        (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n))
        (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
        (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
          (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B n) (native_augmented_simplex_cat B p) V)
        (native_augmented_level_map_func n A B))
      _ _ (native_augmented_face_component_path B p n f)))
    (@eq_trans _ _ _ _
      (@eq_sym _ _ _ (@native_coefficient_pre_hom_path Cat_cart Cat_cart
        (native_augmented_level_coeff n) (native_augmented_level_coeff p) (native_augmented_face_coeff p n f) A B))
      (@eq_trans _ _ _ _
        (@native_coefficient_post_hom_path Cat_cart Cat_cart
          (native_augmented_level_coeff n) (native_augmented_level_coeff p) (native_augmented_face_coeff p n f) A B)
        (@eq_ap (Functor (native_augmented_simplex_cat A n) (native_augmented_simplex_cat A p))
          (Functor (Functor_cart_cat A B) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
          (λ V, @comp_cat_fapp0 (Functor_cart_cat A B)
            (Functor_cart_cat (native_augmented_simplex_cat A p) (native_augmented_simplex_cat B p))
            (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
            (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
              (native_augmented_simplex_cat B p) (native_augmented_simplex_cat A n) (native_augmented_simplex_cat A p) V)
            (native_augmented_level_map_func p A B))
          _ _ (native_augmented_face_component_path A p n f))));

symbol native_augmented_coefficient_face_path [A B : Cat] (F : τ (Functor A B))
 (p n : τ Nat_grpd) (f : τ (FaceCode p n))
 : τ (@= (Functor (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
    (@comp_cat_fapp0 _ _ _ (native_augmented_simplex_face_func B p n f) (@native_augmented_level_map A B n F))
    (@comp_cat_fapp0 _ _ _ (@native_augmented_level_map A B p F) (native_augmented_simplex_face_func A p n f)))
≔ @eq_ap (Functor (Functor_cart_cat A B) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)))
    (Functor (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p))
    (λ H, @fapp0 (Functor_cart_cat A B) (Functor_cart_cat (native_augmented_simplex_cat A n) (native_augmented_simplex_cat B p)) H F)
    _ _ (native_augmented_coefficient_hom_naturality A B p n f);

symbol geometric_augmented_coefficient_hom_naturality (A B : Cat) (p n : τ Nat_grpd)
 (f : τ (FaceCode p n))
 : τ (@= (Functor (Functor_cart_cat A B)
      (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
    (@comp_cat_fapp0 (Functor_cart_cat A B)
      (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B n))
      (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
      (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
        (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B n) (geometric_augmented_simplex_cat B p)
        (geometric_augmented_simplex_face_func B p n f))
      (geometric_augmented_level_map_func n A B))
    (@comp_cat_fapp0 (Functor_cart_cat A B)
      (Functor_cart_cat (geometric_augmented_simplex_cat A p) (geometric_augmented_simplex_cat B p))
      (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
      (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
        (geometric_augmented_simplex_cat B p) (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat A p)
        (geometric_augmented_simplex_face_func A p n f))
      (geometric_augmented_level_map_func p A B)))
≔ @eq_trans _ _ _ _
    (@eq_sym _ _ _ (@eq_ap (Functor (geometric_augmented_simplex_cat B n) (geometric_augmented_simplex_cat B p))
      (Functor (Functor_cart_cat A B) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
      (λ V, @comp_cat_fapp0 (Functor_cart_cat A B)
        (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B n))
        (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
        (@hom_postcomp_func Cat_cart Cat_cart (@id_func Cat_cart)
          (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B n) (geometric_augmented_simplex_cat B p) V)
        (geometric_augmented_level_map_func n A B))
      _ _ (geometric_augmented_face_component_path B p n f)))
    (@eq_trans _ _ _ _
      (@eq_sym _ _ _ (@native_coefficient_pre_hom_path Cat_cart Cat_cart
        (geometric_augmented_level_coeff n) (geometric_augmented_level_coeff p) (geometric_augmented_face_coeff p n f) A B))
      (@eq_trans _ _ _ _
        (@native_coefficient_post_hom_path Cat_cart Cat_cart
          (geometric_augmented_level_coeff n) (geometric_augmented_level_coeff p) (geometric_augmented_face_coeff p n f) A B)
        (@eq_ap (Functor (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat A p))
          (Functor (Functor_cart_cat A B) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
          (λ V, @comp_cat_fapp0 (Functor_cart_cat A B)
            (Functor_cart_cat (geometric_augmented_simplex_cat A p) (geometric_augmented_simplex_cat B p))
            (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
            (@hom_precomp_along_func Cat_cart Cat_cart (@id_func Cat_cart)
              (geometric_augmented_simplex_cat B p) (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat A p) V)
            (geometric_augmented_level_map_func p A B))
          _ _ (geometric_augmented_face_component_path A p n f))));

symbol geometric_augmented_coefficient_face_path [A B : Cat] (F : τ (Functor A B))
 (p n : τ Nat_grpd) (f : τ (FaceCode p n))
 : τ (@= (Functor (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
    (@comp_cat_fapp0 _ _ _ (geometric_augmented_simplex_face_func B p n f) (@geometric_augmented_level_map A B n F))
    (@comp_cat_fapp0 _ _ _ (@geometric_augmented_level_map A B p F) (geometric_augmented_simplex_face_func A p n f)))
≔ @eq_ap (Functor (Functor_cart_cat A B) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)))
    (Functor (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p))
    (λ H, @fapp0 (Functor_cart_cat A B) (Functor_cart_cat (geometric_augmented_simplex_cat A n) (geometric_augmented_simplex_cat B p)) H F)
    _ _ (geometric_augmented_coefficient_hom_naturality A B p n f);
