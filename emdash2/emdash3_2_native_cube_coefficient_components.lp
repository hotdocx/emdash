/*
  Native nerve construction and laws.
  Audited source: native_cube_coefficient_components.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_cube_face_coefficients;
require open emdash.emdash3_2_native_cube_capability_comparison;

symbol NativeCubeFaceComponent (C : Cat) (p n : τ Nat_grpd) (f : τ (RawCubeFaceCode p n)) : Grpd
≔ @= (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C p))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
      (@strict_transfor _ _ _ _ (@native_raw_cube_face_coefficient p n f)))
    (sigma_Fst (@raw_cube_face_action C p n f));

symbol native_raw_cube_face_component_path (C : Cat) [p n : τ Nat_grpd]
 (f : τ (RawCubeFaceCode p n)) : τ (NativeCubeFaceComponent C p n f)
≔ @ind_RawCubeFaceCodeData
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n), NativeCubeFaceComponent C p n f)
    (@eq_refl _ _)
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (NativeCubeFaceComponent C p n f),
      @eq_trans _ _ _ _
        (@eq_ap (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C n))
          (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C p))
          (λ H, @comp_cat_fapp0 _ _ _
            (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
              (@strict_transfor _ _ _ _ (@native_raw_cube_face_coefficient p n f))) H)
          _ _ (native_cube_source_component_path C n))
        (@eq_ap (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C p))
          (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C p))
          (λ H, @comp_cat_fapp0 _ _ _ H (cubical_src_func (CubicalLevel_cat C n))) _ _ previous))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (NativeCubeFaceComponent C p n f),
      @eq_trans _ _ _ _
        (@eq_ap (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C n))
          (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C p))
          (λ H, @comp_cat_fapp0 _ _ _
            (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
              (@strict_transfor _ _ _ _ (@native_raw_cube_face_coefficient p n f))) H)
          _ _ (native_cube_target_component_path C n))
        (@eq_ap (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C p))
          (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C p))
          (λ H, @comp_cat_fapp0 _ _ _ H (cubical_tgt_func (CubicalLevel_cat C n))) _ _ previous))
    (λ p : τ Nat_grpd, λ n : τ Nat_grpd, λ f : τ (RawCubeFaceCode p n),
      λ previous : τ (NativeCubeFaceComponent C p n f),
      @eq_trans _ _ _ _
        (@native_cube_keep_component_path p n (@native_raw_cube_face_coefficient p n f) C)
        (@eq_trans _ _ _ _
          (@eq_ap (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C p))
            (Functor (CubicalLevel_cat C (succ n)) (CubicalLevel_cat C (succ p)))
            (λ H, @nerve_native_arrow_map (CubicalLevel_cat C n) (CubicalLevel_cat C p) H) _ _ previous)
          (@native_arrow_capability_path (CubicalLevel_cat C n) (CubicalLevel_cat C p)
            (sigma_Fst (@raw_cube_face_action C p n f))
            (@nerve_default_functor_pseudo _ _ (sigma_Fst (@raw_cube_face_action C p n f)))
            (sigma_Snd (@raw_cube_face_action C p n f))))) p n f;

symbol native_cube_face_component_path (C : Cat) [p n : τ Nat_grpd] (f : τ (CubeFaceCode p n))
 : τ (@= (Functor (CubicalLevel_cat C n) (CubicalLevel_cat C p))
    (@tapp0_fapp0 Cat_cart Cat_cart _ _ C
      (@strict_transfor _ _ _ _ (@native_cube_face_coefficient p n f))) (@cube_face_action_func C p n f))
≔ @native_raw_cube_face_component_path C p n (@cube_face_code_raw p n f);
