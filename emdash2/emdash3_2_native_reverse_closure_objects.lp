/*
  Native nerve construction and laws.
  Audited source: native_reverse_closure_objects.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_gray_right_closure;
require open emdash.emdash3_2_native_postcomposition_owner;

// Canonical introduction into the old full-image profile. Its raw view is
// the original default-lax transformation; the theorem above establishes the
// profile without adding an operational certificate argument.
injective symbol nerve_lax_profile_transf [A B : Cat] [F G : τ (Functor A B)]
  (e : τ (@Transf A B F G)) : τ (@LaxTransfor A B F G);

rule @lax_transfor _ _ _ _ (@nerve_lax_profile_transf _ _ _ _ $e) ↪ $e;

rule @lax_transfor_underlying _ _ _ _ (@nerve_lax_profile_transf _ _ _ _ $e) ↪ $e;

injective symbol nerve_lax_profile_hom_func [A B : Cat] (F G : τ (Functor A B))
  : τ (Functor (@Transf_cat A B F G) (@LaxTransfor_cat A B F G));

rule @fapp0 _ _ (@nerve_lax_profile_hom_func $A $B $F $G) $e
  ↪ @nerve_lax_profile_transf $A $B $F $G $e;

rule @fapp1_func _ _ (@nerve_lax_profile_hom_func $A $B $F $G) $e $d
  ↪ @id_func (Hom_cat (@Transf_cat $A $B $F $G) $e $d);

rule @fapp1_fapp0 _ _ (@nerve_lax_profile_hom_func _ _ _ _) _ _ $m ↪ $m;

injective symbol nerve_lax_profile_admit_func (A B : Cat)
  : τ (Functor (Functor_cat A B) (@GrayHom_lax A B));

rule @fapp0 _ _ (nerve_lax_profile_admit_func _ _) $F ↪ $F;

rule @fapp1_func _ _ (nerve_lax_profile_admit_func $A $B) $F $G
  ↪ @nerve_lax_profile_hom_func $A $B $F $G;

rule @fapp1_fapp0 _ _ (nerve_lax_profile_admit_func $A $B) $F $G $e
  ↪ @nerve_lax_profile_transf $A $B $F $G $e;

// Canonical image unit and vertical composition, retaining the target
// profile and the same underlying ordinary transformations.
rule @nerve_lax_profile_transf $A $B $F $F (@id _ $F)
  ↪ @id (GrayHom_lax $A $B) $F;

// lhs-audit: keep 1 -- GrayHom is the target profile of this represented composite.
rule @comp_fapp0 (GrayHom_lax $A $B) _ _ _
    (@nerve_lax_profile_transf $A $B $G $H $b)
    (@nerve_lax_profile_transf $A $B $F $G $a)
  ↪ @nerve_lax_profile_transf $A $B $F $H
      (@comp_fapp0 (Functor_cat $A $B) $F $G $H $b $a);

// Canonical profile introduction followed by forgetting is the whole identity.
// This proof-time beta retains the separate runtime profile presentations.
// lhs-audit: keep 1 -- ordinary functor composition of these two actual owners.
unif_rule @comp_fapp0 Cat_cat _ _ _
    (@grayhom_lax_include_func $A $B) (nerve_lax_profile_admit_func $A $B)
  ≡ @id Cat_cat $C
  ↪ [ $C ≡ Functor_cat $A $B ];
